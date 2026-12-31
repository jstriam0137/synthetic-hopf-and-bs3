{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimaryProductComparison where

-- Pass a multiplication square on a product to primary subgroups,
-- keeping both input maps as the actual inclusions in the chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_; +-comm; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period; Reflects)
open import MultipleLift using (Divides)
open import CyclicStabilization using (combine)
import TorsionProduct
import PrimaryPowerComparison
import PowerTorsion
import BoundedKernel
open import RelativeMultiple using (Killed)
open import PrimaryVanishing using (Free)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open IsGroupHom

module Pair (p : ℕ) {A B : Group₀} (a : Comm A) (b : Comm B) where
  module X = PowerTorsion.At {A} a p
  module Y = PowerTorsion.At {B} b p
  P = DirProd A B
  comm : Comm P
  comm x y = ≡-× (a _ _) (b _ _)
  private module Z = PowerTorsion.At {P} comm p
  D = DirProd X.group Y.group
  private
    l : GroupHom P A
    l = fst , makeIsGroupHom λ _ _ → refl
    r : GroupHom P B
    r = snd , makeIsGroupHom λ _ _ → refl

    together : (x : fst A) (y : fst B) (i j : ℕ) →
      Period (p ^ i) A x → Period (p ^ j) B y → Period (p ^ (i + j)) P (x , y)
    together x y i j s t = ≡-×
      (homPresℤ· l (x , y) (pos (p ^ (i + j)))
        ∙ cong (λ n → pos (p ^ n) ℤ[ A ]· x) (+-comm i j)
        ∙ X.lift-period x j i (cong (pos (p ^ j) ℤ[ A ]·_) s ∙ rUnitℤ· A (pos (p ^ j))))
      (homPresℤ· r (x , y) (pos (p ^ (i + j)))
        ∙ Y.lift-period y i j (cong (pos (p ^ i) ℤ[ B ]·_) t ∙ rUnitℤ· B (pos (p ^ i))))

    join : fst D → fst Z.group
    join ((x , s) , (y , t)) = (x , y) , T.map2
      (λ { (i , u) (j , v) → i + j , together x y i j u v }) s t

    split : fst Z.group → fst D
    split (z , s) = (fst z , T.map (λ { (k , t) → k , send {n = p ^ k} l z t }) s) ,
      (snd z , T.map (λ { (k , t) → k , send {n = p ^ k} r z t }) s)

  chart : GroupEquiv D Z.group
  chart = isoToEquiv (iso join split (λ _ → Σ≡Prop (λ _ → T.squash₁) refl)
    (λ _ → ≡-× (Σ≡Prop (λ _ → T.squash₁) refl) (Σ≡Prop (λ _ → T.squash₁) refl))) ,
    makeIsGroupHom (λ _ _ → Σ≡Prop (λ _ → T.squash₁) refl)

module At (p : ℕ) {A B C : Group₀} (a : Comm A) (b : Comm B) (c : Comm C)
  (f : GroupHom A C) (g : GroupHom B C)
  (square : Divides p (combine c f g)) (test : Reflects p (combine c f g)) where
  module Left = Pair p {A} {B} a b
  module Target = PowerTorsion.At {C} c p
  private
    module V = GroupStr (snd C)
    module M = PrimaryPowerComparison.Along p (combine c f g) square test

  chart : GroupEquiv Left.D Target.group
  chart = compGroupEquiv Left.chart (M.Primary.equivalence Left.comm c)

  layer : (k : ℕ) → GroupEquiv (DirProd (Torsion.group A a (p ^ k))
    (Torsion.group B b (p ^ k))) (Torsion.group C c (p ^ k))
  layer k = compGroupEquiv (TorsionProduct.At.chart (p ^ k)
    {A} {B} {Left.P} a b Left.comm idGroupEquiv) (M.AtPower.equivalence Left.comm c k)

  first : (x : fst Left.X.group) →
    fst (fst (fst chart) (x , GroupStr.1g (snd Left.Y.group))) ≡ fst f (fst x)
  first x = cong (fst f (fst x) V.·_) (pres1 (snd g)) ∙ V.·IdR _

  second : (y : fst Left.Y.group) →
    fst (fst (fst chart) (GroupStr.1g (snd Left.X.group) , y)) ≡ fst g (fst y)
  second y = cong (V._· fst g (fst y)) (pres1 (snd f)) ∙ V.·IdL _

Bounded : Group₀ → Type₀
Bounded G = T.∥ Σ[ n ∈ ℕ ] Killed (suc n) G ∥₁

module BoundedPair (p : ℕ) {A B C : Group₀} (c : Comm C)
  (f : GroupHom A C) (g : GroupHom B C)
  (square : Divides p (combine c f g)) (left : Free p B → Divides p f) (small : Bounded A) where
  private
    module V = GroupStr (snd C)
    P = DirProd A B
    l : GroupHom P A
    l = fst , makeIsGroupHom λ _ _ → refl
    r : GroupHom P B
    r = snd , makeIsGroupHom λ _ _ → refl
    pair = combine c f g

    abstract
      both : Bounded B → Bounded P
      both = T.map2 (λ { (n , a) (m , b) → m + n · suc m , λ x → ≡-×
        (homPresℤ· l x (pos (suc n · suc m)) ∙ multiply A (fst x) (suc n) (suc m) ∙ a _)
        (homPresℤ· r x (pos (suc n · suc m))
          ∙ cong (λ j → pos j ℤ[ B ]· snd x) (·-comm (suc n) (suc m))
          ∙ multiply B (snd x) (suc m) (suc n) ∙ b _) }) small

      only : Free p B → Reflects p pair
      only free x t e = ≡-×
        (BoundedKernel.At.reflect p f (left free) small (fst x) (send {n = p} l x t)
          (sym (V.·IdR _) ∙ cong (fst f (fst x) V.·_) (sym (cong (fst g) q ∙ pres1 (snd g))) ∙ e))
        q
        where
        q : snd x ≡ GroupStr.1g (snd B)
        q = free _ (send {n = p} r x t)

  abstract
    test : Bounded B ⊎ Free p B → Reflects p pair
    test = Sum.rec (λ b → BoundedKernel.At.reflect p pair square (both b)) only
