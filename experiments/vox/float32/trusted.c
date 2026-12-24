#include <caml/mlvalues.h>
/* Carries a trusted fact. It computes nothing. */
value trusted_add_nonneg(value a, value b) { return Val_unit; }
