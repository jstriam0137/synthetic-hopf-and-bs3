{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.PrimitiveSignLift where

-- Original integer parity normalization of the universal sign lift.
-- The no-involution premise is the obstruction supplied by the actual
-- universal class; no coefficient divisibility is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Int using (ℤ; pos; isEven)
import Cubical.Data.Int as Int
import Cubical.Data.Int.IsEven as Parity
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.CentralWords as CW

private module Z = C.Operations ℤGroup
bit : Bool → ℤ
bit true = pos 1
bit false = pos 0
representation : (n : ℤ) → Σ[ j ∈ ℤ ] Σ[ b ∈ Bool ] n ≡ Z._·_ (Z._·_ j j) (bit b)
representation n = choose (isEven n) refl
  where
  choose : (b : Bool) → isEven n ≡ b
    → Σ[ j ∈ ℤ ] Σ[ b ∈ Bool ] n ≡ Z._·_ (Z._·_ j j) (bit b)
  choose true parity = part .fst , false , part .snd
    where part = Parity.isEvenTrue n parity
  choose false parity = part .fst , true , part .snd ∙ Int.+Comm (pos 1) (Z._·_ (part .fst) (part .fst))
    where part = Parity.isEvenFalse n parity

module Normalize {ℓ : Level} {G : Group ℓ}
  (k : GroupHom ℤGroup G) (q : GroupHom G BoolGroup)
  (central : (n : ℤ) (g : G .fst)
    → GroupStr._·_ (G .snd) (k .fst n) g ≡ GroupStr._·_ (G .snd) g (k .fst n))
  (over-unit : (n : ℤ) → q .fst (k .fst n) ≡ true)
  (no-involution : (u : G .fst) → q .fst u ≡ false
    → GroupStr._·_ (G .snd) u u ≡ GroupStr.1g (G .snd) → Empty.⊥) where
  open C.Operations G
  private
    module B = GroupStr (BoolGroup .snd)
    module Weight = CW.Weights k
    module Weigh = Weight.Central central
  shift-projects : (u : G .fst) (i : ℤ) → q .fst u ≡ false
    → q .fst (k .fst i · u) ≡ false
  shift-projects u i over = IsGroupHom.pres· (q .snd) (k .fst i) u ∙ cong₂ B._·_ (over-unit i) over
  shift-square : (u : G .fst) (n j : ℤ) (b : Bool)
    → u · u ≡ k .fst n → n ≡ Z._·_ (Z._·_ j j) (bit b)
    → (k .fst (Z.inv j) · u) · (k .fst (Z.inv j) · u) ≡ k .fst (bit b)
  shift-square u n j b square rep = Weigh.product refl refl
    ∙ cong (k .fst (Z._·_ (Z.inv j) (Z.inv j)) ·_) square
    ∙ sym (IsGroupHom.pres· (k .snd) (Z._·_ (Z.inv j) (Z.inv j)) n)
    ∙ cong (k .fst)
      (cong (Z._·_ (Z._·_ (Z.inv j) (Z.inv j))) rep
        ∙ cong (λ z → Z._·_ z (Z._·_ (Z._·_ j j) (bit b))) (sym (Z.invDistr j j))
        ∙ Z.cancel-head (Z._·_ j j) (bit b))
  primitive-lift : (u : G .fst) → q .fst u ≡ false → (n : ℤ) → u · u ≡ k .fst n
    → Σ[ s ∈ G .fst ] ((q .fst s ≡ false) × (s · s ≡ k .fst (pos 1)))
  primitive-lift u over n square = choose (representation n)
    where
    choose : (Σ[ j ∈ ℤ ] Σ[ b ∈ Bool ] n ≡ Z._·_ (Z._·_ j j) (bit b))
      → Σ[ s ∈ G .fst ] ((q .fst s ≡ false) × (s · s ≡ k .fst (pos 1)))
    choose (j , true , rep) = k .fst (Z.inv j) · u , shift-projects u (Z.inv j) over , shift-square u n j true square rep
    choose (j , false , rep) = Empty.rec (no-involution (k .fst (Z.inv j) · u)
      (shift-projects u (Z.inv j) over)
      (shift-square u n j false square rep ∙ IsGroupHom.pres1 (k .snd)))
