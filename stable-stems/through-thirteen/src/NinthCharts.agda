{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthCharts where

-- A bare chart of any one sphere, with no markings, splits the entire
-- ninth diagonal. The same holds for any single level of the relevant
-- homotopy group of the truncated sphere spectrum.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; idIso; compIso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _·_; snotz)
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; prodIso; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import StableStems.Range using (module Stem)
open import MuClassification using (C₂; K; twelve-three)
open import SixClassification using (P)
open import NineGeometric using (A)
open import NineDetector using (Choice)
open import NinthSelector using (choose)
open import UnstableClient using (hopf)
import Cubical.HITs.PropositionalTruncation as T
import NineJamesFour
import NineSplitting as N
import SpectrumCharts

module Charts (c : Choice) where
  open N.With (fst c) (fst (snd c)) (snd (snd c)) public

private
  variable X Y G : Group₀

  infixr 22 _⊠_
  _⊠_ : {B C : Type₀} {m n : ℕ} → Iso B (Fin m) → Iso C (Fin n)
    → Iso (B × C) (Fin (m · n))
  _⊠_ {m = m} {n} f g = compIso (prodIso f g) (Iso-Fin×Fin-Fin· {m} {n})

  two : Iso (fst C₂) (Fin 2)
  two = idIso
  four : Iso (fst K) (Fin 4)
  four = two ⊠ two
  eight : Iso (fst P) (Fin 8)
  eight = two ⊠ four

  o : fst C₂
  o = 0 , tt

  inside : fst A → fst N.D
  inside x = o , x

  Injective : {B C : Type₀} → (B → C) → Type₀
  Injective f = ∀ x y → f x ≡ f y → x ≡ y

  read : {X Y : Group₀} {n : ℕ} (f : fst A → fst X) → Injective f
    → Iso (fst Y) (Fin n) → GroupEquiv X Y → Choice
  read {X = X} {Y = Y} {n} f mono code e = choose
    (λ x → fst (Iso.fun code (value x))) λ x y p → mono (fst x) (fst y)
      (sym (retEq (fst e) (f (fst x)))
        ∙ cong (invEq (fst e)) (isoFunInjective code (value (fst x)) (value (fst y))
          (toℕ-injective {k = n} {fj = Iso.fun code (value (fst x))} {fk = Iso.fun code (value (fst y))} p))
        ∙ retEq (fst e) (f (fst y)))
    where
    value : fst A → fst Y
    value x = fst (fst e) (f x)

  compare : GroupEquiv X G → GroupEquiv Y G → GroupEquiv X Y
  compare t e = compGroupEquiv t (invGroupEquiv e)

  low : GroupEquiv A G → GroupEquiv K G → Choice
  low t e = read (λ x → x) (λ _ _ p → p) four (compare t e)

  mid : GroupEquiv N.D G → GroupEquiv P G → Choice
  mid t e = read inside (λ _ _ → cong snd) eight (compare t e)

  abstract
    exponent : (x : fst A) → pos 2 ℤ[ A ]· x ≡ 1π' 12
    exponent x = T.rec (GroupStr.is-set (snd A) _ _) (λ e →
      NineJamesFour.Mark.exponent A (fst (fst e) ((1 , tt) , (0 , tt))) (e , refl) x)
      twelve-three

  -- The only infinite chart has a free summand. Its coordinate
  -- automatically vanishes on the image of the two-torsion group A.
  module Infinite (e : GroupEquiv (DirProd ℤGroup N.D) (DirProd ℤGroup P)) where
    f : GroupHom A (DirProd ℤGroup N.D)
    fst f x = pos 0 , inside x
    snd f = makeIsGroupHom λ _ _ → refl

    proj : GroupHom (DirProd ℤGroup P) ℤGroup
    fst proj = fst
    snd proj = makeIsGroupHom λ _ _ → refl

    g = compGroupHom f (GroupEquiv→GroupHom e)
    h = compGroupHom g proj

    abstract
      vanishes : (x : fst A) → fst h x ≡ pos 0
      vanishes x = ·lCancel (pos 2) (fst h x) (pos 0)
        (ℤ·≡· (pos 2) (fst h x) ∙ sym (homPresℤ· h x (pos 2))
          ∙ cong (fst h) (exponent x) ∙ IsGroupHom.pres1 (snd h))
        (λ p → snotz (cong abs p))

      faithful : Injective (λ x → snd (fst g x))
      faithful x y p = cong (λ z → snd (snd z))
        (sym (retEq (fst e) (fst f x))
          ∙ cong (invEq (fst e)) (≡-× (vanishes x ∙ sym (vanishes y)) p)
          ∙ retEq (fst e) (fst f y))

    choice : Choice
    choice = choose (λ x → fst (Iso.fun eight (snd (fst g x)))) λ x y p →
      faithful (fst x) (fst y) (isoFunInjective eight (snd (fst g (fst x))) (snd (fst g (fst y)))
        (toℕ-injective {k = 8} {fj = Iso.fun eight (snd (fst g (fst x)))} {fk = Iso.fun eight (snd (fst g (fst y)))} p))

from-two : GroupEquiv K (π'Gr 11 (S₊∙ 2)) → Choice
from-two = low (hopf 9)

from-three : GroupEquiv K A → Choice
from-three e = read (λ x → x) (λ _ _ p → p) four (invGroupEquiv e)

from-four : GroupEquiv P (π'Gr 12 (S₊∙ 4)) → Choice
from-four = mid N.four

from-five : GroupEquiv P (π'Gr 13 (S₊∙ 5)) → Choice
from-five = mid N.five

from-six : GroupEquiv P (π'Gr 14 (S₊∙ 6)) → Choice
from-six = mid N.six

from-seven : GroupEquiv (DirProd P C₂) (π'Gr 15 (S₊∙ 7)) → Choice
from-seven e = read (λ x → inside x , o) (λ _ _ p → cong snd (cong fst p))
  (eight ⊠ two) (compare N.seven e)

from-eight : GroupEquiv (DirProd (DirProd C₂ P) C₂) (π'Gr 16 (S₊∙ 8)) → Choice
from-eight e = read (λ x → (o , inside x) , o) (λ _ _ p → cong snd (cong snd (cong fst p)))
  ((two ⊠ eight) ⊠ two) (compare N.eight e)

from-nine : GroupEquiv (DirProd C₂ P) (π'Gr 17 (S₊∙ 9)) → Choice
from-nine e = read (λ x → o , inside x) (λ _ _ p → cong snd (cong snd p))
  (two ⊠ eight) (compare N.nine e)

from-ten : GroupEquiv (DirProd ℤGroup P) (π'Gr 18 (S₊∙ 10)) → Choice
from-ten e = Infinite.choice (compare N.ten e)

from-stable : (k : ℕ) → GroupEquiv P (Stem.G 9 k) → Choice
from-stable k = mid (N.ninth-stem k)

from-spectrum : (k : ℕ) → GroupEquiv P (SpectrumCharts.G 9 k) → Choice
from-spectrum k = mid (N.spectrum k)
