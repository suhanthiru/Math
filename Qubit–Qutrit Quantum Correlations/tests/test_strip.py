from check_strip import run
from field_global import check as fields
from rare_radius import check as radius

def test_strip_algebra():
    run(818091,48)

def test_noncommuting_field_derivatives():
    fields()
    radius()
