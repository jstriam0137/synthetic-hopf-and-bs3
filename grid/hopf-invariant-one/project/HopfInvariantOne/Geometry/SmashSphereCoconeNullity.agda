{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashSphereCoconeNullity where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm; discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as First
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Orientation
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Equiv
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNull as Extend
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Nat

module At {A V W : Pointed₀} (f : A →∙ V) (g : A →∙ W) (Z : Pointed₀) (d : ℕ)
  (c : P.Cocone f g Z) (maps : isSet (A →∙ EM∙ ℤ/2 d)) where
  private
    K = EM∙ ℤ/2 d
    module E = Extend.Construction f g K using (null-from-arms)
    module N = Nat.Construction f g using (post; rec-post)
  abstract
    kill : ((u : Z →∙ K) → PT.∥ u ∘∙ c .fst ≡ const∙ V K ∥₁)
      → ((u : Z →∙ K) → PT.∥ u ∘∙ c .snd .fst ≡ const∙ W K ∥₁)
      → (x : coHomRed d ℤ/2 Z) → coHomFun∙ d (P.Universal.rec f g Z c) x ≡ 0ₕ∙ d
    kill a b = ST.elim (λ _ → ST.isSetPathImplicit) (λ u → Iso.inv ST.PathIdTrunc₀Iso (PT.rec PT.squash₁ (λ l →
      PT.map (λ r → sym (N.rec-post u c) ∙ E.null-from-arms (N.post u c) l r (maps _ _ _ _)) (b u)) (a u)))

module Sphere (n t : ℕ) where
  private
    Z = S₊∙ (suc n) ⋀∙ S₊∙ t
    b = suc n + t
    module T = First.Initial (n + t) using (zero-degree; other-degree)
    module Off (d : ℕ) where
      e = Equiv.pull ℤ/2 d (Orientation.At.orientation (suc n) t)
      to-zero : ((y : coHomRed d ℤ/2 (S₊∙ b)) → y ≡ 0ₕ∙ d) → (x : coHomRed d ℤ/2 Z) → x ≡ 0ₕ∙ d
      to-zero kill x = sym (retEq (e .fst) x) ∙ cong (invEq (e .fst)) (kill (e .fst .fst x) ∙ sym (IsGroupHom.pres1 (e .snd))) ∙ retEq (e .fst) _
  module Map {A : Pointed₀} (s : A →∙ Z) (top : (x : coHomRed b ℤ/2 Z) → coHomFun∙ b s x ≡ 0ₕ∙ b) where
    abstract
      every : ∀ d (x : coHomRed d ℤ/2 Z) → coHomFun∙ d s x ≡ 0ₕ∙ d
      every zero x = cong (coHomFun∙ 0 s) (Off.to-zero 0 T.zero-degree x) ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} 0 s .snd)
      every (suc d) with discreteℕ (suc d) b
      ... | yes e = subst (λ k → (x : coHomRed k ℤ/2 Z) → coHomFun∙ k s x ≡ 0ₕ∙ k) (sym e) top
      ... | no neq = λ x → cong (coHomFun∙ (suc d) s) (Off.to-zero (suc d) (T.other-degree d neq) x)
        ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} (suc d) s .snd)
