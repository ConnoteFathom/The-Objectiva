"""Construction-only onset lineage for prospective conditional deadlines.

The accepted raw calculator is retained for historical reproducibility.
This wrapper requires replay of explicit preparation-origin records.
No empirical calibration fit, certification, or execution is implied.
"""
from dataclasses import asdict, dataclass, replace

from experiments import claim005_force_design as f
from experiments import claim005_pilot as p
from experiments import claim005_qualification as q


@dataclass(frozen=True)
class PreparationDraw:
    draw_id:str
    calibration_blocks:tuple[str,...]
    draw:p.JointDraw
    history:tuple[tuple[float,float],...]

    def __post_init__(self):
        if (not isinstance(self.draw_id,str) or not self.draw_id or
            not isinstance(self.draw,p.JointDraw) or not isinstance(self.calibration_blocks,tuple) or
            not self.calibration_blocks or any(not isinstance(x,str) or not x.startswith("calibration:")
                                               for x in self.calibration_blocks)):
            raise ValueError("invalid preparation provenance")
        if not isinstance(self.history,tuple) or not self.history:
            raise ValueError("preparation must have an explicit positive-duration history")
        for pair in self.history:
            if not isinstance(pair,tuple) or len(pair)!=2:
                raise ValueError("invalid history segment")
            u,duration=pair
            if q._finite(u)<0 or q._finite(duration)<=0:
                raise ValueError("invalid history segment")


def propagate_onset(preparation):
    """Numerical replay from an explicit preparation origin.

    Use continuation checkpoints throughout the preparation. Reject an
    onset that would silently erase a positive logarithmic coordinate on
    conversion to the displayed JointDraw. No solver enclosure is claimed.
    """
    if not isinstance(preparation,PreparationDraw):
        raise ValueError("explicit preparation-origin record required")
    d=preparation.draw
    state=(d.c,d.e,d.a)
    for u,duration in preparation.history:
        state=p._advance(d,state,u,duration).checkpoint
    c,e,a=state.state
    if (state.has_c and c==0.) or (state.log_e is not None and e==0.):
        raise ValueError("positive onset coordinate cannot be represented")
    onset=replace(d,c=c,e=e,a=a)
    body={"origin":"intervention_onset","preparation_sha256":q.digest(asdict(preparation)),
          "draw_id":preparation.draw_id,"calibration_blocks":list(preparation.calibration_blocks),
          "history":[list(pair) for pair in preparation.history],
          "checkpoint":asdict(state),"onset_draw":asdict(onset),
          "scope":"numerical preparation replay only; not measurement coverage"}
    return {**body,"sha256":q.digest(body)}


def reconcile_onsets(preparations,records,*,expected_ids,calibration_roster):
    """Require entire prospective inventory and replay each onset.
    A changed tag, checkpoint, draw or source digest cannot survive replay
    by merely rehashing the record. This is consistency, not authentication.
    """
    expected=p._expected_roster(expected_ids)
    roster=p._expected_roster(calibration_roster)
    if any(not isinstance(b,str) or not b.startswith("calibration:") for b in roster):
        raise ValueError("noncalibration block in fit roster")
    preparations=tuple(preparations);records=tuple(records)
    if any(not isinstance(d,PreparationDraw) for d in preparations):
        raise ValueError("bare JointDraw not eligible")
    ids=[d.draw_id for d in preparations]
    if len(ids)!=len(expected) or set(ids)!=expected:
        raise ValueError("missing or duplicate preparation draw")
    if any(len(d.calibration_blocks)!=len(roster) or not set(d.calibration_blocks)<=roster for d in preparations):
        raise ValueError("invalid calibration resample roster")
    if (len(records)!=len(expected) or
        {r.get("draw_id") for r in records}!=expected):
        raise ValueError("missing or duplicate onset record")
    supplied={r["draw_id"]:r for r in records}
    rebuilt=[propagate_onset(d) for d in preparations]
    for r in rebuilt:
        if q.digest(r)!=q.digest(supplied[r["draw_id"]]):
            raise ValueError("onset does not match preparation replay")
    return [p.JointDraw(**r["onset_draw"]) for r in rebuilt],q.digest(rebuilt)


def conditional_deadline(result,preparations,records,initial_upper,schedule,*,expected_ids,
                         calibration_roster,force_verification_sha256):
    """Point-only forward path for the next design; never an empirical gate."""
    draws,lineage=reconcile_onsets(preparations,records,expected_ids=expected_ids,
                                  calibration_roster=calibration_roster)
    result=f.qualified_high_force(result,draws,initial_upper,schedule,
                                  force_verification_sha256=force_verification_sha256)
    body={"status":"POINT_ONLY","fixture_decision":result,
          "onset_inventory_sha256":lineage,
          "scope":"supplied preparation profiles; empirical coverage and execution not authorized"}
    return {**body,"sha256":q.digest(body)}
