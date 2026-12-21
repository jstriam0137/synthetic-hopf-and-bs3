{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleInversionLift where

-- Lift inversion on ΩS³ to the twelve-skeleton. Its projection to
-- the top cell is unchanged by the lift, as detected by H¹².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed using (pt; typ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.CellCollapse using (collapse)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import TorusSmallRestriction using (BT)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.CellChain as Cells
import CircleInversion

private
  point : (n : ℕ) → Dim.Dimension ℓ-zero n Unit
  point 0 = Dim.unit
  point (suc n) = Dim.weaken (point n)

  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    Dim.Dimension ℓ-zero n X → Dim.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = Dim.pushout n (λ _ → tt) a (Dim.sphere n) (point (suc n)) (Dim.weaken d)

  abstract
    raise : {X : Type₀} (dim : Dim.Dimension ℓ-zero 12 X) (c : isConnected 4 X)
      (i : X → R) → isConnectedFun 13 i →
      T.∥ Σ[ h ∈ (X → X) ] ((x : X) → fst (i (h x)) ≡ sym (fst (i x))) ∥₁
    raise {X} dim c i e = T.rec T.squash₁ (λ u →
      T.map (λ v → (fst ∘ v) , (λ x → cong fst (snd (v x))))
        (dim (λ x → fiber i (sym (fst (i x)) , u x)) (λ x → e _))) reach
      where
      value : X → typ BT
      value x = b (sym (fst (i x)))
      reach : T.∥ ((x : X) → pt BT ≡ value x) ∥₁
      reach = Tr.rec T.squash₁ (λ p → T.∣ (λ x → p ∙ cong ext (snd c Tr.∣ x ∣ₕ)) ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
          (pt BT) (ext (fst c))))
        where
        ext : Tr.∥ X ∥ 4 → typ BT
        ext = Tr.rec (Tr.isOfHLevelTrunc 4) value

    detect : {X : Type₀} (dim : Dim.Dimension ℓ-zero 12 X)
      (u v : X → S₊ 12) → Path (coHom 12 X) ST.∣ Tr.∣_∣ₕ ∘ u ∣₂ ST.∣ Tr.∣_∣ₕ ∘ v ∣₂ →
      T.∥ u ≡ v ∥₁
    detect dim u v e = T.rec T.squash₁ (λ q → T.map
      (λ a → funExt (fst ∘ a)) (dim (λ x → fiber (cong Tr.∣_∣ₕ) (funExt⁻ q x))
        (λ x → isConnectedCong 13 _ (truncation-unit-connected 14) (funExt⁻ q x))))
      (Iso.fun ST.PathIdTrunc₀Iso e)

module On (s : Model) where
  open Model s using (earlier; a₁₅)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄; r₁₂; e₁₂)
  open Enhanced e using (t; a₈; a₉; a₁₀)
  X = P.cofib a₁₁
  j : P.cofib a₁₂ → R
  j x = Model.read s (P.inr (P.inr (P.inr (P.inr x))))
  i : X → R
  i = j ∘ P.inr
  g : X → L
  g = fst ∘ i
  q : X → S₊ 12
  q = collapse

  abstract
    dim₁₁ : Dim.Dimension ℓ-zero 11 (P.cofib a₁₀)
    dim₁₁ = attach 10 a₁₀ (attach 9 a₉ (attach 8 a₈ (Cells.On.dim t)))

  private
    abstract
      dim : Dim.Dimension ℓ-zero 12 X
      dim = attach 11 a₁₁ dim₁₁

      cover : isConnectedFun 14 j
      cover = isConnectedComp _ _ 14 (isConnectedComp _ _ 14 (isConnectedFunSubtr 14 4 _ (Model.connected s))
        (inrConnected 14 (λ _ → tt) (Model.a₁₆ s) (isConnected→isConnectedFun 14 (isConnectedSubtr 14 3 (sphereConnected 16)))))
        (isConnectedComp _ _ 14
          (inrConnected 14 (λ _ → tt) a₁₅ (isConnected→isConnectedFun 14 (isConnectedSubtr 14 2 (sphereConnected 15))))
          (isConnectedComp _ _ 14
            (inrConnected 14 (λ _ → tt) a₁₄ (isConnected→isConnectedFun 14 (isConnectedSubtr 14 1 (sphereConnected 14))))
            (inrConnected 14 (λ _ → tt) a₁₃ (isConnected→isConnectedFun 14 (sphereConnected 13)))))

      earlier-cover : isConnectedFun 13 i
      earlier-cover = isConnectedComp j P.inr 13 (isConnectedFunSubtr 13 1 j cover)
        (inrConnected 13 (λ _ → tt) a₁₂ (isConnected→isConnectedFun 13 (sphereConnected 12)))

      fixed : (h : X → X) → ((x : X) → g (h x) ≡ sym (g x)) → T.∥ q ∘ h ≡ q ∥₁
      fixed h p = detect dim (q ∘ h) q (sym (compare h)
        ∙ CircleInversion.same i (i ∘ h) p ST.∣ u ∣₂ ∙ compare (λ x → x))
        where
        el : Iso (R → coHomK 12) (P.cofib a₁₂ → coHomK 12)
        el = elim.isIsoPrecompose j 14 (λ _ → coHomK 12 , Tr.isOfHLevelTrunc 14) cover
        u : R → coHomK 12
        u = Iso.inv el (Tr.∣_∣ₕ ∘ r₁₂)
        compare : (f : X → X) → coHomFun 12 (i ∘ f) ST.∣ u ∣₂ ≡ ST.∣ Tr.∣_∣ₕ ∘ q ∘ f ∣₂
        compare f = cong ST.∣_∣₂ (funExt λ x → funExt⁻ (Iso.sec el (Tr.∣_∣ₕ ∘ r₁₂)) (P.inr (f x))
          ∙ cong Tr.∣_∣ₕ (e₁₂ (f x)))

  open import Cubical.Data.Sigma using (_×_)
  abstract
    flip : isConnected 4 X → T.∥ Σ[ h ∈ (X → X) ] (g ∘ h ≡ sym ∘ g) × (q ∘ h ≡ q) ∥₁
    flip c = T.rec T.squash₁ (λ { (h , p) → T.map (λ r → h , funExt p , r) (fixed h p) })
      (raise dim c i earlier-cover)
