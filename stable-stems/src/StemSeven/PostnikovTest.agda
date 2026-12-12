{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PostnikovTest where

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import StemSeven.JamesThirdCell using (Nonzero)
import StemSeven.JamesReading as J
import StemSeven.JamesMixedCup as M

private
  module PostnikovCup where
    -- Ten-truncated data suffice because the obstruction lives on S¹¹.
    -- This permits the ten-truncation of ΩS⁵ itself as the input.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.GroupoidLaws using (cong-∙∙)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Truncation using (∣_∣ₕ)
    open import Cubical.ZCohomology.GroupStructure using (0ₖ)
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
    import StemSeven.JamesDimension as D
    import StemSeven.JamesBottomCover as K
    import StemSeven.JamesPairing as X
    open import StemSeven.JamesAdemPair using (Relation)
    open import StemSeven.JamesAdemObstruction using (Detector; OnStage; module Test)
    open import StemSeven.JamesInteger using (G; u; axis)
    import StemSeven.JamesBottomCollapse as C

    Truncated : Relation → Type₀
    Truncated R = (x : coHomK 4) (y : coHomK 8) → isOfHLevel 12 (R x y)

    module Obstruct (d : Detector) (R : Relation) (tr : Truncated R) (s : OnStage R)
      (null : Test.Null d R) where
      open Detector d
      open Test d using (z; red)
      private
        A = Σ[ x ∈ coHomK 4 ] Σ[ y ∈ coHomK 8 ] R x y × (y ≡ 0ₖ 8)
        levelA : isOfHLevel 12 A
        levelA = isOfHLevelΣ 12 (isOfHLevelPlus 6 (Tr.isOfHLevelTrunc 6)) λ x →
          isOfHLevelΣ 12 (isOfHLevelPlus 2 (Tr.isOfHLevelTrunc 10)) λ y → isOfHLevel× 12 (tr x y)
            (isOfHLevelPlus 2 (isOfHLevelPath 10 (Tr.isOfHLevelTrunc 10) _ _))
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
          (isContr→isProp (sphereConnected 11) ∣ t ∣ₕ ∣ ptSn 11 ∣ₕ)

        conflict : (f : S₊∙ 11 →∙ J.Q.fib) →
          C.quote-bottom ∘∙ f ≡ K.spherical-cover →
          (Σ[ h ∈ M.Trivialization ] M.Extension h) → ⊥
        conflict f eq (h , ext) = PT.rec2 isProp⊥ (λ a p → detect λ w →
          cong ρ (sym (cong (λ g → g w) p)) ∙
          Test.null-susp d g c (same a) (X.coordinates w)) (agree h) (X.product h ext)
          where
          m = fst (fst ext)
          g : S₊ 11 → typ M.K
          g t = m (fst K.spherical-cover t)
          c = loop (project (fst f (ptSn 11)))
          same : Agreement h → (t : S₊ 11) → cong ρ (g t) ≡ c
          same a t = cong (cong ρ)
            (cong m (sym (cong (λ j → fst j t) eq)) ∙ snd ext (fst f t))
            ∙ factor h a (fst f t) ∙ cong loop (constant (fst f) t)
        no-lift : (x : fst G) → fst axis x ≡ u → ⊥
        no-lift = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → isProp⊥))) λ f q →
          PT.rec2 isProp⊥ (conflict f) (Iso.fun ST.PathIdTrunc₀Iso q) M.relative-mixed-map

      nonzero : Nonzero
      nonzero p = PT.rec isProp⊥ (λ { (v , q) → no-lift v q }) (C.L.Ker-B→fib⊂Im-A→B 9 u p)

-- Only one truncation step is left. The reduced cube vanishes on
-- P₁₁(ΩS⁵). Vanishing on P₁₀(ΩS⁵) suffices, with no choice of P¹.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Sum using (inl; inr; _⊎_; isOfHLevel⊎)
open import Cubical.ZCohomology.GroupStructure
open import StemSeven.LoopPower
open import StemSeven.JamesAdemCube using (cube; plus-case; minus-case; double)
open import StemSeven.JamesAdemPair using (module Extend)
open import StemSeven.JamesAdemOperation using (Half)
open import StemSeven.JamesModThree using (module Twelve; level-twelve; signed)
open import StemSeven.JamesModThreeCross using (detects)
open import StemSeven.JamesAdemObstruction using (Detector; OnStage)
import StemSeven.JamesModThreeWeak as Operation
import StemSeven.JamesQuadratic as Q

open Twelve using (ρ)

P₁₁ = Tr.∥ L ∥ 13
P₁₀ = Tr.∥ L ∥ 12
lower : P₁₁ → P₁₀
lower = Tr.rec (isOfHLevelSuc 12 (Tr.isOfHLevelTrunc 12)) Tr.∣_∣ₕ
ξ : P₁₀ → coHomK 4
ξ = Tr.rec (isOfHLevelPlus 6 (Tr.isOfHLevelTrunc 6)) linear

Null : P₁₀ → Type₀
Null x = ρ (cube (ξ x)) ≡ ρ (0ₖ 12)
Test = PT.∥ ((x : P₁₀) → Null x) ∥₁

abstract
  upstairs : PT.∥ ((x : P₁₁) → Null (lower x)) ∥₁
  upstairs = PT.map (λ h → Tr.elim {B = λ x → Null (lower x)}
    (λ _ → isOfHLevelPath' 13 Twelve.truncated _ _) h) reduced

private
  j = fst J.read-word
  top : typ J.stage → coHomK 8
  top w = Tr.∣ fst J.collapse w ∣ₕ
  Relation : coHomK 4 → coHomK 8 → Type₀
  Relation x y = (Σ[ v ∈ P₁₀ ] ξ v ≡ x) × (Half x y ⊎ Half x (-ₖ_ {n = 8} y))
  small : PostnikovCup.Truncated Relation
  small x y = isOfHLevel× 12 (isOfHLevelΣ 12 (Tr.isOfHLevelTrunc 12)
    (λ _ → isOfHLevelPlus 6 (isOfHLevelPath 6 (Tr.isOfHLevelTrunc 6) _ _)))
    (isOfHLevel⊎ 10 (isOfHLevelPlus 2 (isOfHLevelPath 10 (Tr.isOfHLevelTrunc 10) _ _))
      (isOfHLevelPlus 2 (isOfHLevelPath 10 (Tr.isOfHLevelTrunc 10) _ _)))
  half-stage : HalfLaw → (w : typ J.stage) → Half (M.linear w) (Q.quadratic₂ w)
  half-stage h w = transport (cong₂ Half (linear-stage w) (quadratic-stage w)) (h (j w))

  stage : HalfLaw → PT.∥ OnStage Relation ∥₁
  stage h = orient Q.collapse-calibration
    where
    axis : (w : typ J.stage) → Σ[ v ∈ P₁₀ ] ξ v ≡ M.linear w
    axis w = Tr.∣ j w ∣ₕ , linear-stage w
    orient : (ST.∣ Q.quadratic₂ ∣₂ ≡ ST.∣ top ∣₂)
      ⊎ (ST.∣ Q.quadratic₂ ∣₂ ≡ -ₕ ST.∣ top ∣₂) → PT.∥ OnStage Relation ∥₁
    orient (inl p) = PT.map (λ r w → axis w , inl
      (subst (Half (M.linear w)) (funExt⁻ r w) (half-stage h w))) (Iso.fun ST.PathIdTrunc₀Iso p)
    orient (inr p) = PT.map (λ r w → axis w , inr
      (subst (Half (M.linear w)) (funExt⁻ r w) (half-stage h w))) (Iso.fun ST.PathIdTrunc₀Iso p)

  dz : ρ (double (0ₖ 12)) ≡ ρ (0ₖ 12)
  dz = cong ρ (rUnitₖ 12 _)
  d : Detector
  Detector.Y d = Twelve.Z
  Detector.conn d = level-twelve
  Detector.ρ d t = ρ (double t)
  Detector.detect d e = detects (λ w → e w ∙ dz)

  law : ((v : P₁₀) → Null v) → (x : coHomK 4) (y : coHomK 8) →
    Relation x y → StemSeven.JamesAdemObstruction.Test.red d x y ≡ ρ (double (0ₖ 12))
  law h x y ((v , e) , inl a) = cong ρ (plus-case x y a ∙ cong cube (sym e)) ∙ h v ∙ sym dz
  law h x y ((v , e) , inr a) = cong ρ (minus-case x y a)
    ∙ signed (cube x) (cong ρ (cong cube (sym e)) ∙ h v) ∙ sym dz

abstract
  nonzero : Test → Nonzero
  nonzero test p = PT.rec2 isProp⊥ (λ h s → PostnikovCup.Obstruct.nonzero d Relation small s (law h) p)
    test (PT.rec PT.squash₁ stage half)

private
  module From (f : Operation.Operation) where
    module O = Operation.On f
    R : coHomK 4 → coHomK 8 → Type₀
    R x _ = O.φ x ≡ O.φ (0ₖ 4)
    module E = Extend R (λ _ _ → isConnectedSubtr 6 2 (isConnectedPath 8 O.connected _ _))
    loop-null : PT.∥ ((a : L) → O.φ (linear a) ≡ refl) ∥₁
    loop-null = PT.rec PT.squash₁ (λ on-pairs → PT.map
      (λ s → Iso.inv (elim.isIsoPrecompose j 9
         (λ a → (O.φ (linear a) ≡ refl) , isOfHLevelPath' 9 O.truncated _ _)
         (isConnectedFunSubtr 9 3 j J.M.read-connected))
         (λ a → cong O.φ (linear-stage a) ∙ s a ∙ O.zero))
      (E.section on-pairs)) O.on-pairs

    apply : Operation.Null f → Test
    apply h = PT.map (λ a x → h (ξ x) (Tr.elim {B = λ t → O.φ (ξ t) ≡ refl}
      (λ _ → isOfHLevelPlus 3 (isOfHLevelPath' 9 O.truncated _ _)) a x)) loop-null

abstract
  from-cube : Operation.Test → Test
  from-cube = PT.rec PT.squash₁ λ { (f , h) → From.apply f h }
