{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ChainInjection where

-- A null reading in π₁₀(S³) gives a free nullhomotopy in ΩS³.
-- The circle fibre contributes no obstruction on S⁹. Lift the
-- resulting homotopy back through the eleven-connected comparison
-- and restore the pointing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isOfHLevelPath'; isOfHLevelPlus; isPropΠ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; ptSn; sphereElim)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.FromThree using (S)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.CellChain using (Chain)
import StemSeven.CellChain as Cells

private
  F : L → Type₀
  F z = pt BT ≡ b z

  abstract
    total : (g : S₊ 9 → R) → ((x : S₊ 9) → power 1 (fst (g x)) ≡ refl) →
      (x : S₊ 9) → g x ≡ g (ptSn 9)
    total g p x = shrink x ∙ sym (shrink (ptSn 9))
      where
      q : (x : S₊ 9) → fst (g x) ≡ refl
      q x = rUnit (fst (g x)) ∙ p x
      a : S₊ 9 → F refl
      a x = subst F (q x) (snd (g x))
      equality : (x : S₊ 9) → a x ≡ a (ptSn 9)
      equality = sphereElim 8 {A = λ z → a z ≡ a (ptSn 9)}
        (λ z → isOfHLevelPlus 7 (isOfHLevelPath' 2
          (isOfHLevelPath' 3 (Tr.isOfHLevelTrunc 4) (pt BT) (b refl)) _ _)) refl
      shrink : (x : S₊ 9) → g x ≡ (refl , a (ptSn 9))
      shrink x = ΣPathP (q x , toPathP (equality x))

    lift-paths : {A : Type₀} (u : A → R) → isConnectedFun 11 u →
      (g : S₊ 9 → A) → ((x : S₊ 9) → u (g x) ≡ u (g (ptSn 9))) →
      T.∥ ((x : S₊ 9) → g x ≡ g (ptSn 9)) ∥₁
    lift-paths u c g p = T.map (λ s x → fst (s x)) (Dim.sphere 9
      (λ x → fiber (cong {x = g x} {y = g (ptSn 9)} u) (p x))
      (λ x → isConnectedCong 10 u c _))

module On (t : Chain R) where
  open Cells.On t
  X₁₀∙ = P.cofib∙ a₉
  f : X₁₀ → L
  f = fst ∘ link

  private
    module A = Read.Along 8 X₁₀∙ f
    abstract
      comparison : isConnectedFun 11 link
      comparison = isConnectedComp read _ 11 (isConnectedFunSubtr 11 1 _ connected)
        (inrConnected 11 (λ _ → tt) a₁₀ (isConnected→isConnectedFun 11 (sphereConnected 10)))

      reflect : (g : S₊∙ 9 →∙ X₁₀∙) → fst A.read ST.∣ g ∣₂ ≡ GroupStr.1g (snd S) →
        ST.∣ g ∣₂ ≡ ST.∣ const∙ _ _ ∣₂
      reflect g p = T.rec (ST.squash₂ _ _) (λ e → T.rec (ST.squash₂ _ _)
        (λ h → cong ST.∣_∣₂ (constantPointed≡ g (funExt λ x → h x ∙ snd g)))
        (lift-paths link comparison (fst g) (total (link ∘ fst g) e)))
        (Sphere.to-null 8 (f ∘ fst g) 1 (GroupStr.·IdR (snd S) _ ∙ A.natural g ∙ p))

  abstract
    injective : isInjective (Read.Along.read 8 X₁₀∙ f)
    injective = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) reflect
