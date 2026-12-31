{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicParityFactor where

-- A map from A × C₂ₙ to a group of exponent two factors canonically
-- through A × C₂. The factor is an isomorphism as soon as the map is
-- onto and both coordinates of the reduction vanish on the kernel.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open IsGroupHom

C₂ = ℤGroup/ 2
private
  module U = GroupStr (snd C₂)
  unit : fst C₂
  unit = 1 , tt

  two : (x : fst C₂) → Period 2 C₂ x
  two = ℤ/2-elim {A = Period 2 C₂} refl refl

module Even (A : Group₀) (n : ℕ) where
  m = suc (n · 2)
  N = ℤGroup/ suc m
  Whole = DirProd A N
  Reduced = DirProd A C₂
  private
    module A = GroupStr (snd A)
    module V = GroupStr (snd N)
    module W = GroupStr (snd Whole)
    module C = Chart m N idGroupEquiv
    g = C.generator
    bounded : Period (suc m) C₂ unit
    bounded = multiply C₂ unit (suc n) 2 ∙ cong (pos (suc n) ℤ[ C₂ ]·_) (two unit)
      ∙ rUnitℤ· C₂ (pos (suc n))

  parity = Generated.hom C₂ unit m bounded
  reduce : GroupHom Whole Reduced
  reduce = GroupHomDirProd idGroupHom parity

  lift : fst C₂ → fst N
  lift = ℤ/2-elim {A = λ _ → fst N} V.1g g
  section : fst Reduced → fst Whole
  section (i , j) = i , lift j

  abstract
    right : (v : fst Reduced) → fst reduce (section v) ≡ v
    right (i , j) = ≡-× refl (back j)
      where
      gen : g ≡ (1 , tt)
      gen = sym (V.·IdR g) ∙ C.generates (1 , tt)
      back : (k : fst C₂) → fst parity (lift k) ≡ k
      back = ℤ/2-elim {A = λ k → fst parity (lift k) ≡ k}
        (pres1 (snd parity)) (cong (fst parity) gen ∙ U.·IdR unit)

  module For {G : Group₀} (f : GroupHom Whole G) (twoG : (x : fst G) → Period 2 G x) where
    private
      module G = GroupStr (snd G)
      axis : GroupHom N Whole
      axis = (λ x → A.1g , x) , makeIsGroupHom λ i j → ≡-× (sym (A.·IdR _)) refl
      p = compGroupHom axis f
      t = fst p g
      line = Generated.hom G t 1 (twoG t)

      abstract
        small : (j : fst C₂) → fst line j ≡ fst p (lift j)
        small = ℤ/2-elim {A = λ j → fst line j ≡ fst p (lift j)} (sym (pres1 (snd p))) (G.·IdR t)

        read : (x : fst N) → fst p x ≡ fst p (lift (fst parity x))
        read x = cong (fst p) (sym (C.generates x)) ∙ homPresℤ· p g (pos (fst x))
          ∙ cong (pos (fst x) ℤ[ G ]·_) (sym (G.·IdR t))
          ∙ sym (homPresℤ· line unit (pos (fst x))) ∙ small (fst parity x)

        pair : (a : fst A) (x : fst N) → fst f (a , x) ≡ fst f (a , V.1g) G.· fst p x
        pair a x = cong (fst f) (sym (≡-× (A.·IdR a) (V.·IdL x))) ∙ pres· (snd f) (a , V.1g) (fst axis x)

    abstract
      formula : (x : fst Whole) → fst f x ≡ fst f (section (fst reduce x))
      formula (a , b) = pair a b ∙ cong (fst f (a , V.1g) G.·_) (read b) ∙ sym (pair a (lift (fst parity b)))

    induced : GroupHom Reduced G
    fst induced v = fst f (section v)
    snd induced = makeIsGroupHom λ x y → cong (λ z → fst f (section z))
      (sym (pres· (snd reduce) (section x) (section y)
        ∙ cong₂ (GroupStr._·_ (snd Reduced)) (right x) (right y)))
      ∙ sym (formula (section x W.· section y)) ∙ pres· (snd f) (section x) (section y)

    chart : isSurjective f → ((x : fst Whole) → isInKer f x → isInKer reduce x) → GroupEquiv Reduced G
    chart onto test = BijectionIsoToGroupEquiv (bijIso induced
      (λ v p → sym (right v) ∙ test (section v) p)
      (λ y → T.map (λ { (v , t) → fst reduce v , sym (formula v) ∙ t }) (onto y)))
