{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CofiberArmCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module At {D C L R : Pointed₀} (v : D →∙ C) (l : L →∙ C) (r : R →∙ C) (d : ℕ) where

  module Q = Exact.Exact v ℤ/2 d
  private
    H : Pointed₀ → Type₀
    H = coHomRed d ℤ/2
    module A (Y : Pointed₀) = AbGroupStr (coHomRedGr d ℤ/2 Y .snd)
    pull : {Y Z : Pointed₀} → (Y →∙ Z) → H Z → H Y
    pull = coHomFun∙ d
    diff : {Y Z : Pointed₀} (h : Y →∙ Z) (u z : H Z)
      → pull h (A._-_ Z u z) ≡ A._-_ Y (pull h u) (pull h z)
    diff {Y} h u z = M.pres· u _ ∙ cong (A._+_ Y (pull h u)) (M.presinv z)
      where module M = IsGroupHom (coHomHom∙ {G = ℤ/2} d h .snd)
    read : {Y : Pointed₀} → (Y →∙ C) → H Q.C.Cofiber → H Y
    read h t = pull h (Q.quotient-pullback .fst t)
    add : {Y : Pointed₀} (h : Y →∙ C) (s t : H Q.C.Cofiber) →
      read h (A._+_ Q.C.Cofiber s t) ≡ A._+_ Y (read h s) (read h t)
    add h s t = cong (pull h) (IsGroupHom.pres· (Q.quotient-pullback .snd) s t)
      ∙ IsGroupHom.pres· (coHomHom∙ {G = ℤ/2} d h .snd) _ _

  Residual = (u : H C) → pull l u ≡ 0ₕ∙ d → pull r u ≡ 0ₕ∙ d → pull v u ≡ 0ₕ∙ d

  module Split {U V : Pointed₀} (p : Q.C.Cofiber →∙ U) (q : Q.C.Cofiber →∙ V)
    (l′ : L →∙ U) (r′ : R →∙ V)
    (ll : (x : typ L) → p .fst (Q.C.quotient .fst (l .fst x)) ≡ l′ .fst x)
    (lr : (x : typ R) → p .fst (Q.C.quotient .fst (r .fst x)) ≡ pt U)
    (rl : (x : typ L) → q .fst (Q.C.quotient .fst (l .fst x)) ≡ pt V)
    (rr : (x : typ R) → q .fst (Q.C.quotient .fst (r .fst x)) ≡ r′ .fst x) where

    private
      module E = Exact.Functor ℤ/2 d
      entry : {Y Z : Pointed₀} (a : Y →∙ C) (e : Q.C.Cofiber →∙ Z) (b : Y →∙ Z)
        → ((x : typ Y) → e .fst (Q.C.quotient .fst (a .fst x)) ≡ b .fst x)
        → (x : H Z) → read a (pull e x) ≡ pull b x
      entry a e b h x = E.compose a Q.C.quotient (pull e x) ∙ E.compose (Q.C.quotient ∘∙ a) e x
        ∙ E.homotopy (e ∘∙ (Q.C.quotient ∘∙ a)) b h x

    kill : isSurjective (coHomHom∙ {G = ℤ/2} d l′) → isSurjective (coHomHom∙ {G = ℤ/2} d r′)
      → Residual → Kills v d
    kill left right residual u = PT.rec2 (ST.squash₂ _ _) use (left (pull l u)) (right (pull r u))
      where
      use : (Σ[ x ∈ H U ] pull l′ x ≡ pull l u) → (Σ[ y ∈ H V ] pull r′ y ≡ pull r u) → pull v u ≡ 0ₕ∙ d
      use (x , px) (y , py) = sym unchanged ∙ residual (A._-_ C u z) (zero-on l L-read) (zero-on r R-read)
        where
        s = pull p x
        t = pull q y
        e = A._+_ Q.C.Cofiber s t
        z = Q.quotient-pullback .fst e
        L-read = add l s t ∙ cong₂ (A._+_ L) (entry l p l′ ll x ∙ px)
          (entry l q (const∙ L V) rl y ∙ E.constant L V y) ∙ A.+IdR L _
        R-read = add r s t ∙ cong₂ (A._+_ R) (entry r p (const∙ R U) lr x ∙ E.constant R U x)
          (entry r q r′ rr y ∙ py) ∙ A.+IdL R _
        zero-on : {Y : Pointed₀} (h : Y →∙ C) → pull h z ≡ pull h u → pull h (A._-_ C u z) ≡ 0ₕ∙ d
        zero-on {Y} h eq = diff h u z ∙ cong (A._-_ Y (pull h u)) eq ∙ A.+InvR Y _
        unchanged = diff v u z ∙ cong (A._-_ D (pull v u)) (Q.composite-zero e)
          ∙ cong (A._+_ D (pull v u)) (sym (A.+IdL D _) ∙ A.+InvR D (A.0g D)) ∙ A.+IdR D _
