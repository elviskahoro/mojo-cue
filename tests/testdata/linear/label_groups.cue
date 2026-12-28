// Validates label_groups.json: Linear exclusive label groups, group name ->
// bare member names (``billing`` is Linear's ``email.billing``). That file is
// the one map behind rule validation and LinearHandler.
import "list"

#Name: =~"^[a-z][a-z0-9_-]*$"

rules: [string]: [...#Name] & list.MinItems(2) & list.UniqueItems()
