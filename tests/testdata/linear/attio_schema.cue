package attiorules

import "list"

// Mirrors validate_attio_rules in inbox/attio_rules.py; tests/test_attio_rules.py
// runs every fixture in testdata/attio/ through both.

#Value: string & =~"[^\\s\\p{Z}\\x0b\\x1c-\\x1f\\x85]"

#Leaf: {
	fact:  "kind"
	op:    "equals"
	value: "person" | "company-only" | "unknown"
} | {
	fact:  "list" | "do-not-email"
	op:    "equals"
	value: #Value
} | {
	fact: "kind" | "list" | "do-not-email"
	op:   "exists"
}

#Cond: #Leaf | {all: [...#Cond] & list.MinItems(1)} | {any: [...#Cond] & list.MinItems(1)}

#Action: {type: "archive"} | {type: "label", name: #Value}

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
