{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesAdemObstruction where

-- If a detected cup on the fibre already has a nullhomotopy over
-- low-dimensional Postnikov data, the relative sphere cannot lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import StemSeven.JamesDimension as D
import StemSeven.JamesReading as J
import StemSeven.JamesMixedCup as M
import StemSeven.JamesMixedBoundary as B
import StemSeven.JamesBottomCover as K
import StemSeven.JamesPairing as X
open import StemSeven.JamesAdemPair using (Relation)

record Detector : Type₁ where
  field
    Y : Type₀
    conn : isConnected 11 Y
    ρ : coHomK 12 → Y
    detect : ((p : S₊ 4 × S₊ 8) → ρ (X.cross p) ≡ ρ (0ₖ 12)) → ⊥

Truncated : Relation → Type₀
Truncated R = (x : coHomK 4) (y : coHomK 8) → isOfHLevel 10 (R x y)

OnStage : Relation → Type₀
OnStage R = (w : typ J.stage) → R (M.linear w) ∣ fst J.collapse w ∣ₕ

module Test (d : Detector) where
  open Detector d
  z = ρ (0ₖ 12)
  red : coHomK 4 → coHomK 8 → Y
  red x y = ρ (x ⌣ₖ y)
  Null : Relation → Type₀
  Null R = (x : coHomK 4) (y : coHomK 8) → R x y → red x y ≡ z

  module Low (R : Relation) (tr : Truncated R) (s : OnStage R) (null : Null R) where
    A = Σ[ x ∈ coHomK 4 ] Σ[ y ∈ coHomK 8 ] R x y × (y ≡ 0ₖ 8)
    levelA : isOfHLevel 10 A
    levelA = isOfHLevelΣ 10 (isOfHLevelPlus 4 (Tr.isOfHLevelTrunc 6)) λ x →
      isOfHLevelΣ 10 (Tr.isOfHLevelTrunc 10) λ y → isOfHLevel× 10 (tr x y)
        (isOfHLevelPath 10 (Tr.isOfHLevelTrunc 10) _ _)
    project : typ J.Q.fib → A
    project (w , p) = M.linear w , ∣ fst J.collapse w ∣ₕ , s w , cong ∣_∣ₕ p
    loop : A → z ≡ z
    loop (x , y , r , p) = sym (null x y r) ∙∙ cong (red x) p ∙∙ cong ρ (⌣ₖ-0ₖ 4 8 x)
    Agreement : M.Trivialization → Type₀
    Agreement h = (w : typ J.stage) → cong ρ (h w) ≡ null (M.linear w) ∣ fst J.collapse w ∣ₕ (s w)
    agree : (h : M.Trivialization) → PT.∥ Agreement h ∥₁
    agree h = PT.map (λ g w → subst F (retEq e w) (g (fst e w)))
      (D.dim-stage₂ (λ t → F (invEq e t)) (λ t → isConnectedPath 9 (isConnectedPath 10 conn _ _) _ _))
      where
      F : typ J.stage → Type₀
      F w = cong ρ (h w) ≡ null (M.linear w) ∣ fst J.collapse w ∣ₕ (s w)
      e = J.J₂.C≃J₂
    factor : (h : M.Trivialization) → Agreement h → (v : typ J.Q.fib) →
      cong ρ (M.fibre-loop h v) ≡ loop (project v)
    factor h a (w , p) = cong-∙∙ ρ (sym (h w)) (cong (λ v → _⌣ₖ_ {n = 4} {m = 8} (M.linear w) ∣ v ∣ₕ) p)
      (⌣ₖ-0ₖ 4 8 (M.linear w))
      ∙ cong (λ r → sym r ∙∙ cong (red (M.linear w)) (cong ∣_∣ₕ p) ∙∙
        cong ρ (⌣ₖ-0ₖ 4 8 (M.linear w))) (a w)
    constant : (f : S₊ 11 → typ J.Q.fib) (t : S₊ 11) → project (f t) ≡ project (f (ptSn 11))
    constant f t = cong (Tr.rec levelA (λ x → project (f x)))
      (isContr→isProp (isConnectedSubtr 10 2 (sphereConnected 11)) ∣ t ∣ₕ ∣ ptSn 11 ∣ₕ)

  -- A constant family of loops has null delooping even when the
  -- common loop itself is unspecified.
  null-susp : (L : S₊ 11 → typ M.K) (p : z ≡ z) →
    ((t : S₊ 11) → cong ρ (L t) ≡ p) → (t : S₊ 12) → ρ (B.deloop L t) ≡ z
  null-susp L p same north = refl
  null-susp L p same south = sym p
  null-susp L p same (merid t i) k =
    (_◁_ {A = λ j → z ≡ p (~ j)} {a₁ = refl} (same t) (λ j l → p (l ∧ ~ j))) k i
