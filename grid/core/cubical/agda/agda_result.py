"""Classify proof validity and the separate strict laptop time criterion."""


def timed_result(proof_code, seconds):
    in_time = seconds < 7200
    proof_ok = proof_code == 0
    if not proof_ok:
        outcome, exit_code = 'failed', max(1, proof_code)
    elif in_time:
        outcome, exit_code = 'passed', 0
    else:
        outcome, exit_code = 'time-target-failed', 2
    return {'proof_exit_code': proof_code, 'proof_check_succeeded': proof_ok,
            'under_7200_seconds': in_time, 'acceptance': outcome, 'exit_code': exit_code}


def confirmed_outcome(receipt, process_code):
    if 'seconds' not in receipt or 'proof_exit_code' not in receipt:
        return 'failed'
    expected = timed_result(receipt['proof_exit_code'], receipt['seconds'])
    if any(receipt.get(name) != value for name, value in expected.items()):
        return 'failed'
    if process_code != expected['exit_code']:
        return 'failed'
    if expected['proof_check_succeeded'] and not receipt.get('sources_rehashed_after_validation'):
        return 'failed'
    return expected['acceptance']
