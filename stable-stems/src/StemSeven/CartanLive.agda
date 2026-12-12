{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanLive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import StemSeven.CubeGenerator using (X; c)
open import StemSeven.CartanTerms using (terms)

private
  module CartanTest where
    -- The iterated reduced power is nonzero on CP³ × CP³ for
    -- every choice of additive structure in degree three.
    open import Cubical.Foundations.Pointed
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import StemSeven.CartanMixed using (module Work; K; e)
    open import StemSeven.LineCartan using (twocube)
    open import StemSeven.CupBinomial using (cube)

    abstract
      use-class : (A : Type₀) (v : coHom 2 A)
        → ((a : A → coHomK 2) → ST.∣ a ∣₂ ≡ v → ⊥) → ⊥
      use-class A v r = ST.elim {B = λ w → w ≡ v → ⊥}
        (λ _ → isProp→isSet (isPropΠ λ _ → isProp⊥)) r v refl

    module Test (T U : Pointed₀) (red : coHomK 12 → typ (Ω T))
      (add : (v w : coHomK 12) → red (v +ₖ w) ≡ red v ∙ red w)
      (ep : (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl)
      (ρ : coHomK 8 → typ (Ω U))
      (add' : (v w : coHomK 8) → ρ (v +ₖ w) ≡ ρ v ∙ ρ w)
      (φ : coHomK 4 → typ (Ω U)) (ψ : typ (Ω U) → typ (Ω T))
      (add'' : (v w : typ (Ω U)) → ψ (v ∙ w) ≡ ψ v ∙ ψ w)
      (line : PT.∥ ((x y : K) → φ (x ⌣ₖ y) ≡ ρ (terms x y)) ∥₁)
      (sphere : (a : S₊ 6) (v : K) → ψ (ρ (e a ⌣ₖ v)) ≡ red (e a ⌣ₖ twocube v))
      (nz : (a : X → K) → ST.∣ a ∣₂ ≡ c →
        ((x y : X) → red (cube (a x) ⌣ₖ cube (a y)) ≡ refl) → ⊥) where
      op : coHomK 8 → typ (Ω T)
      op v = ψ (ρ v)
      plus : (x y : coHomK 8) → op (x +ₖ y) ≡ op x ∙ op y
      plus x y = cong ψ (add' x y) ∙ add'' (ρ x) (ρ y)
      module M = Work T red add ep op plus sphere
      right : coHomK 4 → typ (Ω T)
      right x = ψ (φ x)

      abstract
        product : (a : X → K) → ST.∣ a ∣₂ ≡ c →
          ((x y : X) → right (a x ⌣ₖ a y) ≡ refl) → ⊥
        product a u p = PT.rec isProp⊥ (λ r → PT.rec isProp⊥ (nz a u)
          (M.reflect a (λ x y → cong ψ (sym (r (a x) (a y))) ∙ p x y))) line

        live : ((x : coHomK 4) → right x ≡ refl) → ⊥
        live p = use-class X c (λ a u → product a u (λ x y → p (a x ⌣ₖ a y)))

-- The iterated reduced power is nonzero on CP³ × CP³ for
-- every choice of additive structure in degree three.
open import StemSeven.LineCartan using (reduce; add)
import StemSeven.SphericalCartan as S
open import StemSeven.PowerCoefficients using (T₁₃; module D₁₂)
open import StemSeven.CartanMixed using (module Work; K)
open import StemSeven.OddPlane using (period; Low)
open import StemSeven.ReducedPower using (ThreeLaw; additive₃)
open import StemSeven.JamesThirdCell using (Nonzero)
import StemSeven.CartanHigher as H
import StemSeven.CartanFormula as C
import StemSeven.CubeProduct as Product
import StemSeven.PowerOdd as O
import StemSeven.PowerFibre as F
import StemSeven.OddTest as A

open import StemSeven.CubeReduction using (Y)

module On (h : ThreeLaw) where
  module P = O.On h
  module Q = C.Cartan h
  module B = CartanTest.Test T₁₃ Y (fst D₁₂.op) D₁₂.add period reduce add P.φ P.ψ P.add Q.formula
    (λ a v → F.On.on-integral h (S.cup 5 1 a v) ∙ H.On.sphere h a v) Product.nonzero
  open B public using (module M; product; live)

abstract
  test : A.Test
  test = PT.map (λ h → h , On.live h) additive₃

  nonzero : Low → Nonzero
  nonzero low = A.uniform low On.live
