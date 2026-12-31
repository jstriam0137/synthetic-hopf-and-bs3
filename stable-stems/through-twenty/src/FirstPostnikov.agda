{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FirstPostnikov where

-- The first Postnikov projection. For a (d−1)-connected pointed type
-- and a chart on π_d, this gives the actual connected map to K(V,d).
-- No presentation, decidable equality or choice of representatives
-- for the coefficient group is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Path using (Square≃doubleComp)
open import Cubical.Foundations.Isomorphism using (Iso; isoToPath)
open import Cubical.Foundations.Equiv using (invEq; retEq; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Nat.Order using (suc-≤-suc)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.EilenbergMacLane1 as B
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (deloop-connected-map)
import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as Layer
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import LoopCoefficients using (compare; iso; Ab)
import FundamentalClassifier as Base

Projection : (X Y : Pointed₀) → ℕ → Type
Projection X Y n = Σ[ f ∈ X →∙ Y ] isConnectedFun n (fst f)

private
  module Suspension (n : ℕ) (X : Pointed₀) (c : isConnected (3 + n) (typ X))
    (V : Ab) where
    d = suc n
    U : Pointed₀
    U = Unit , tt
    q : U →∙ X
    q = const∙ _ _
    F = fiber∙ q
    loops : Iso (typ (Ω X)) (typ F)
    Iso.fun loops p = tt , p
    Iso.inv loops = snd
    Iso.sec loops _ = refl
    Iso.ret loops _ = refl

    connected : isConnected (suc d) (typ F)
    connected = subst (isConnected (suc d)) (isoToPath loops) (isConnectedPath (suc d) c (pt X) (pt X))

    module E = Layer.Evaluation q
    module R = E.Range d d connected (isConnected→isConnectedFun (suc d) connected)
    Y = EM∙ V (suc d)
    ev = fst E.E.evaluation

    module Extend (g : Ω X →∙ Ω Y) where
      arcs : typ E.E.layer → typ Y
      arcs (inl _) = pt Y
      arcs (inr _) = pt Y
      arcs (push a i) = fst g (snd a) (~ i)

      D = elim.isIsoPrecompose ev (2 + suc d) (λ _ → typ Y , hLevelEM V (suc d))
        (isConnectedFun≤ (2 + suc d) (2 + (d + d)) ev
          (suc-≤-suc (suc-≤-suc (n , +-suc n d))) (R.evaluation-connected (isConnectedSubtr' n 3 c)))

      u = Iso.inv D arcs
      h = Iso.sec D arcs
      module Beta (v : typ X → typ Y) (e : (λ z → v (ev z)) ≡ arcs) where
        a = funExt⁻ e (inr tt)
        b = funExt⁻ e (inl tt)
        f : X →∙ Y
        f = v , a

        endpoint : a ≡ b
        endpoint = doubleCompPath-filler refl a refl
          ∙ cong (λ z → refl ∙∙ a ∙∙ z) (sym (snd g))
          ∙ fst (Square≃doubleComp a b refl (fst g refl)) (λ i j → e j (push (tt , refl) (~ i)))

        on-loops : fst (Ω→ f) ≡ fst g
        on-loops = funExt λ p → cong (λ z → sym a ∙∙ cong v p ∙∙ z) endpoint
          ∙ fst (Square≃doubleComp (cong v p) (fst g p) a b) (λ i j → e i (push (tt , p) (~ j)))

      open Beta u h public

    deloop : Projection (Ω X) (EM∙ V d) (2 + d) → Projection X Y (3 + d)
    deloop (g , k) = L.f , deloop-connected-map (2 + d) L.f
      (isConnectedSubtr' d 2 c) (isConnectedSubtr' n 3 (isConnectedEM (suc d)))
      (subst (isConnectedFun (2 + d)) (sym L.on-loops)
        (isConnectedComp (fst (fst e)) (fst g) (2 + d)
          (isEquiv→isConnected _ (snd (fst e)) (2 + d)) k))
      where
      e = iso (compare d) V
      module L = Extend (≃∙map e ∘∙ g)

projection : (n : ℕ) (X : Pointed₀) → isConnected (2 + n) (typ X) → (V : Ab) →
  GroupEquiv (πGr n X) (AbGroup→Group V) → Projection X (EM∙ V (suc n)) (3 + n)
projection zero X c V e = subst (λ G → Projection X (B.EM₁ G , B.embase) 3)
  (fst (GroupPath _ _) e)
  (((λ x → invEq w Tr.∣ x ∣) , retEq w B.embase) ,
    isConnectedComp (invEq w) Tr.∣_∣ 3 (isEquiv→isConnected _ (snd (invEquiv w)) 3)
      (truncation-unit-connected 3))
  where w = Base.At.classify X c
projection (suc n) X c V e = Suspension.deloop n X c V
  (projection n (Ω X) (isConnectedPath (2 + n) c (pt X) (pt X)) V
    (compGroupEquiv (GroupIso→GroupEquiv (GrIso-πΩ-π {A = X} n)) e))
