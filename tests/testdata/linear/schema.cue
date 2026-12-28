package filterrules

import "list"

// Mirrors validate_rules in inbox/filters.py; tests/test_filters.py runs every
// fixture in testdata/ through both, so they cannot drift apart.

#Value: string & =~"\\S"

#Address: {
	field: "from" | "to"
	op:    "equals" | "contains" | "domain"
	value: #Value
}

#Subject: {
	field: "subject"
	op:    "equals" | "contains"
	value: #Value
}

#Classifier: {
	field: "subject"
	op:    "classifier"
	value: "subprocessor-notice" | "terms-or-privacy-update" | "sales-tax-notice" | "registration-confirmation" | "pending-approval" | "security-notice" | "sign-in-approved" | "sign-in-alert" | "subscription-canceled"
}

#Header: {
	field: =~"^header:[a-z0-9-]+$"
	op:    "equals" | "contains" | "regex"
	value: #Value
} | {
	field: =~"^header:[a-z0-9-]+$"
	op:    "exists"
}

#Cond: #Address | #Subject | #Classifier | #Header | {all: [...#Cond] & list.MinItems(1)} | {any: [...#Cond] & list.MinItems(1)}

#Action: {type: "archive"} | {type: "trash"} | {type: "label", name: #Value} | {type: "priority", level: "urgent" | "high" | "medium" | "low"} | {type: "rewrite-title"}

#Rule: {
	id:       =~"^[a-z0-9-]+$"
	enabled:  bool
	priority: int
	when:     #Cond
	do: [...#Action] & list.MinItems(1)
	stop: bool
}

rules: [...#Rule]

// Rule ids are unique: a repeated id gives its key two different indexes.
_ids: {for i, r in rules {"\(r.id)": i}}

// Linear label groups are exclusive: a rule may add at most one member of each.
// Copy of label_groups.json; test_cue_groups_match_json keeps them equal.
_exclusiveGroups: {
	Billing: ["billing", "invoice", "receipt"]
	Meetups: ["already_registered", "meetups"]
}
for _, r in rules for g, members in _exclusiveGroups {
	_ok: "\(r.id)": true & (len([for a in r.do if a.type == "label" if list.Contains(members, a.name) {a.name}]) <= 1)
}
