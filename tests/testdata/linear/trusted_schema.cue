package trustedsenders

import "list"

// TRUSTED_SENDERS: lowercase addresses, sorted, no duplicates. Mirrors
// validate_trusted_senders in inbox/filters.py.

// The field is named `rules` only because the shared cue helper passes `-l rules:`.
rules: [...=~"^[a-z0-9._%+-]+@[a-z0-9.-]+\\.[a-z]{2,}$"] & list.UniqueItems() & list.IsSorted(list.Ascending)
