{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CubeProduct where

-- A mixed test in degree twelve. The two Euler classes belong to
-- independent copies of CP³. No Künneth isomorphism is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.CupBinomial using (cube)
open import StemSeven.PowerCoefficients
open import StemSeven.TenCoefficient
open import StemSeven.CubeSuspension using (Div)
open import StemSeven.LoopCoefficient using (triple)
open import StemSeven.CubeGenerator using (X; dimension; c; survives)
import StemSeven.CubeGenerator as Gen
open import StemSeven.CubeQuotient using (chart; unit; q; detect)
open import StemSeven.JamesDimension using (section-connectivity)
open import StemSeven.OddPlane using (connected)
import StemSeven.CubePairing as P
import StemSeven.SlantSix as S

private
  e : S₊ 6 → coHomK 6
  e x = Tr.∣ x ∣ₕ
  module Test (V : Pointed₀) (red : coHomK 12 → pt V ≡ pt V)
    (add : (x y : coHomK 12) → red (x +ₖ y) ≡ red x ∙ red y)
    (kill : (x : coHomK 12) → red (triple x) ≡ refl)
    (zero : red (0ₖ 12) ≡ refl) (conn : isConnected 13 (pt V ≡ pt V))
    (a : X → coHomK 2) (u : ST.∣ a ∣₂ ≡ c) where
    v : X → coHomK 6
    v x = cube (a x)
    h : S₊ 6 → X → pt V ≡ pt V
    h x y = red (e x ⌣ₖ v y)
    Y = X → pt V ≡ pt V
    abstract
      sphere : ((x y : X) → red (v x ⌣ₖ v y) ≡ refl) →
        T.∥ ((x : S₊ 6) (y : X) → h x y ≡ refl) ∥₁
      sphere p = T.rec T.squash₁ (λ r → T.map (λ t x → funExt⁻ (t x))
        (detect Y (section-connectivity 6 dimension 7 (λ _ → pt V ≡ pt V) (λ _ → conn))
          h (λ _ _ → refl) (λ x → funExt (r x))))
        (P.In.all V red add kill zero v
          (cong (fst (fst chart)) (cong Gen.cube u) ∙ unit) p (λ x → e (q x)))

  module End (a : X → coHomK 2) (u : ST.∣ a ∣₂ ≡ c) where
    module A = Test T₁₃ (fst D₁₂.op) D₁₂.add D₁₂.three (snd D₁₂.op) connected a u
    open A using (v; h)
    abstract
      bottom : ((x : X) → fst D₆.op (v x) ≡ refl) → ⊥
      bottom r = survives (subst (λ b → Div 6 (Gen.cube b +ₕ Gen.cube b)) u
        (exact₆ X dimension (λ x → v x +ₖ v x)
          (λ x → D₆.add (v x) (v x) ∙ cong₂ _∙_ (r x) (r x) ∙ sym (rUnit refl))))
      read : ((x : S₊ 6) (y : X) → h x y ≡ refl) → ⊥
      read p = bottom λ y → S.down (v y) (λ x → p x y)

abstract
  nonzero : (a : X → coHomK 2) → ST.∣ a ∣₂ ≡ c →
    ((x y : X) → fst D₁₂.op (cube (a x) ⌣ₖ cube (a y)) ≡ refl) → ⊥
  nonzero a u p = T.rec isProp⊥ (End.read a u) (End.A.sphere a u p)
