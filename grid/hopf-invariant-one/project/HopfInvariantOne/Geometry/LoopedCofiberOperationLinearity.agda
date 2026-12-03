{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberOperationLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice; substSubst⁻)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; isProp≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as M
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedStableOperationDesuspension as D
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

private
  H : Pointed₀ → ℕ → Type₀
  H X d = coHomRed d ℤ/2 X
  move : {X Y : Pointed₀} (f : X →∙ Y) {i j : ℕ} (p : i ≡ j) (z : H Y i) →
    subst (H X) p (coHomFun∙ i f z) ≡ coHomFun∙ j f (subst (H Y) p z)
  move {X} {Y} f = substCommSlice (H Y) (H X) (λ d → coHomFun∙ d f)

module At {A B A' B' : Pointed₀} (p : A →∙ B) (q : A' →∙ B') (r : ℕ)
  (a : A →∙ (Ω^ r) A') (b : B →∙ (Ω^ r) B') (square : Ω^→ r q ∘∙ a ≡ b ∘∙ p) where
  private
    X = cofib∙ (p .fst)
    Y = cofib∙ (q .fst)
    X' = L.suspendObject r X
    module F = M.Square p q r a b square using (suspended; pull)
  module In (k e : ℕ) (stable : e < suc k) (θ : Op.Operations e .fst) where
    private
      module O = D.In k e stable θ using (act; high; input; output; input-align; output-align; linear)
      i = D.in-degree r k
      j = D.out-degree r k e
    regraded : H Y (r + suc k) → H Y (r + (suc k + e))
    regraded z = subst (H Y) (sym j) (O.act r Y .fst (subst (H Y) i z))
    abstract
      linear : (z : H Y (r + suc k)) → F.pull (suc k + e) .fst (regraded z)
        ≡ Act.At.On.action k e stable θ X .fst (F.pull (suc k) .fst z)
      linear z = sym (O.output-align r X (coHomFun∙ (r + (suc k + e)) F.suspended (regraded z)))
        ∙ cong (O.output r X .fst) (move F.suspended j (regraded z)
          ∙ cong (coHomFun∙ (suc ((r + k) + e)) F.suspended) (substSubst⁻ (H Y) j (O.act r Y .fst v))
          ∙ sym (Act.At.natural (r + k) e (O.high r) θ F.suspended v))
        ∙ O.linear r X (coHomFun∙ (suc (r + k)) F.suspended v)
        ∙ cong (O.act 0 X .fst) (cong (O.input r X .fst) (sym (move F.suspended i z)) ∙ O.input-align r X (coHomFun∙ (r + suc k) F.suspended z))
        ∙ cong (λ u → Act.At.On.action k e u θ X .fst (F.pull (suc k) .fst z)) (isProp≤ (O.high 0) stable)
        where
        v : H Y (suc (r + k))
        v = subst (H Y) i z
