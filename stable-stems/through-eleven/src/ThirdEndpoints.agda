{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdEndpoints where

-- A nonzero class of order three spans the same subgroup in every
-- stable third stem. This removes independent signs in a dual bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; eight)
open import StemSeven.ThirdBound using (third)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; image-postcompose)
open import HigherStems.HopfPrimary using (module Three)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import DegreeEndpoints using (Zero; module At)
import StemSeven.ThirdChart as Chart
import Cubical.HITs.PropositionalTruncation as T

module Axis (k : ℕ) where
  G = Three.G k
  private module U = GroupStr (snd G)
  Killed : fst G → Type₀
  Killed x = pos 3 ℤ[ G ]· x ≡ U.1g

  Exact : fst G → Type₀
  Exact x = Killed x × (¬ (x ≡ U.1g))

  private
    module K = Torsion G (π'-comm (k + 6) {A = S₊∙ (Three.dimension k)}) 3
    e = Three.stabilize k
    f = GroupEquiv→GroupHom e
    scale : fst G → fst G
    scale x = pos 8 ℤ[ G ]· x

    abstract
      image : ImageBound 3 scale
      image = image-via scale (λ z → fst f (pos 8 ℤ[ Three.G 0 ]· z))
        (λ x → T.∣ invEq (fst e) x , homPresℤ· f _ (pos 8)
          ∙ cong scale (secEq (fst e) x) ∣₁)
        (image-postcompose (pos 8 ℤ[ Three.G 0 ]·_) (fst f) third)

      small : Bound 3 (fst K.group)
      small l u = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ K.scale
        (sym (snd (eight 1) G (fst (u i)) (snd (u i)))
          ∙ cong (pos (fst (eight 1)) ℤ[ G ]·_) (p i j r)
          ∙ snd (eight 1) G (fst (u j)) (snd (u j))) })
        (image l (λ i → fst (u i)))

  abstract
    multiple : (x y : fst G) → Exact x → Killed y → Σ[ n ∈ ℕ ] pos n ℤ[ G ]· x ≡ y
    multiple x y (p , nz) q = fst (invEq chart (y , q)) , cong fst (secEq chart (y , q))
      where
      module M = Chart.On.Inside G x p nz K.scale p
      open import Cubical.Foundations.Equiv using (_≃_)
      open import Cubical.Data.Fin.Base using (Fin)
      chart : Fin 3 ≃ fst K.group
      chart = fst (M.chart small)

module Y = Axis 4
module Z = Axis 7
F = Three.Representative 4
G = Three.Representative 7

private
  abstract
    target : (f : F) (n : ℕ) → ST.∣ degree 8 n ∘∙ f ∣₂ ≡ pos n ℤ[ Y.G ]· ST.∣ f ∣₂
    target f n = prove ST.∣ f ∣₂
      where
      open import Cubical.Foundations.Equiv using (_≃_)
      e : fst (Three.G 3) ≃ fst Y.G
      e = fst (Three.step 3)
      open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
      open import Cubical.Algebra.Group.Morphisms using (GroupHom)
      p : GroupHom Y.G Y.G
      p = π'∘∙Hom 11 (degree 8 n)
      prove : (x : fst Y.G) → fst p x ≡ pos n ℤ[ Y.G ]· x
      prove x = subst (λ u → fst p u ≡ pos n ℤ[ Y.G ]· u) (secEq e x)
        (ST.elim {B = λ v → fst p (fst e v) ≡ pos n ℤ[ Y.G ]· fst e v}
          (λ _ → ST.isSetPathImplicit) (λ v → target-degree v n) (invEq e x))

module Change (f f' : F) (g g' : G)
  (u : Y.Exact ST.∣ f ∣₂) (v : Z.Exact ST.∣ g ∣₂)
  (u' : Y.Killed ST.∣ f' ∣₂) (v' : Z.Killed ST.∣ g' ∣₂) where
  private
    a = Y.multiple ST.∣ f ∣₂ ST.∣ f' ∣₂ u u'
    b = Z.multiple ST.∣ g ∣₂ ST.∣ g' ∣₂ v v'
  open At f f' g g' 3 (fst a) (fst b)
    (target f (fst a) ∙ snd a) (source-degree 14 (fst b) g ∙ snd b) public
