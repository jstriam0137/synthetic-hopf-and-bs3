{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayAtomicTensorWords where

-- Ordered words of binary generators have concrete polynomial tensor
-- representatives independent of the finite rectangle used to encode
-- them. Concatenation of the polynomials is word concatenation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Bool.Base using (true; false)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.HITs.FreeComMonoids.Base as FC
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MayMonomialReconstruction as Rec
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rect
import HopfInvariantOne.Algebra.BinarySubset as Bits
import HopfInvariantOne.Algebra.CubicFrobenius as Frobenius
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayConcatenation as MC
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Meas
import HopfInvariantOne.Algebra.SquarefreeRectangles as Flat
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as Pr
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Atomic
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words

Cell = ℕ × ℕ  -- generator index minus one, Frobenius bit
Word : ℕ → Type₀
Word zero = Unit
Word (suc n) = Cell × Word n

append : (n m : ℕ) → Word n → Word m → Word (n + m)
append zero m tt y = y
append (suc n) m (c , x) y = c , append n m x y

module Tensor (arity : ℕ) where
  private
    module D = Filtration.Construction arity
    module P = Rec.Construction arity

  cell : F.Fin arity → Cell → D.P.Monomial
  cell s (j , t) = D.W.M.power FC.⟦ s , j ⟧ (Frobenius.twoPower t)

  monomial : (n : ℕ) → (F.Fin n → F.Fin arity) → Word n → D.P.Monomial
  monomial zero slots tt = FC.ε
  monomial (suc n) slots (c , x) = cell (slots F.zero) c FC.· monomial n (λ i → slots (F.suc i)) x

  value : (n : ℕ) → (F.Fin n → F.Fin arity) → Word n → D.Ring .fst
  value n slots x = D.P.monomial-value (monomial n slots x)

  appended : (n m : ℕ) (slots : F.Fin (n + m) → F.Fin arity) (x : Word n) (y : Word m)
    → monomial (n + m) slots (append n m x y)
      ≡ monomial n (λ i → slots (Concat.left n m i)) x FC.· monomial m (λ i → slots (Concat.right n m i)) y
  appended zero m slots tt y = sym (FC.identityₗ _)
  appended (suc n) m slots (c , x) y = cong (cell (slots F.zero) c FC.·_) (appended n m (λ i → slots (F.suc i)) x y)
    ∙ FC.assoc _ _ _

  prod-unit : (n : ℕ) (f : F.Fin n → D.P.Monomial) → ((i : F.Fin n) → f i ≡ FC.ε) → P.productFin n f ≡ FC.ε
  prod-unit zero f all = refl
  prod-unit (suc n) f all = cong₂ FC._·_ (all F.zero) (prod-unit n _ (λ i → all (F.suc i))) ∙ FC.identityₗ FC.ε

  prod-single : (n : ℕ) (i : F.Fin n) (f : F.Fin n → D.P.Monomial)
    → ((j : F.Fin n) → ¬ (j ≡ i) → f j ≡ FC.ε) → P.productFin n f ≡ f i
  prod-single (suc n) F.zero f other = cong (f F.zero FC.·_) (prod-unit n _ (λ j → other (F.suc j) FP.snotz)) ∙ FC.identityᵣ _
  prod-single (suc n) (F.suc i) f other = cong₂ FC._·_ (other F.zero FP.znots)
    (prod-single n i _ (λ j ne → other (F.suc j) (λ same → ne (FP.injSucFin same)))) ∙ FC.identityₗ _

poly : (n : ℕ) → Word n → Filtration.Construction.Ring n .fst
poly n x = Tensor.value n n (λ s → s) x

rename : (a b : ℕ) (ren : F.Fin a → F.Fin b) (n : ℕ) (slot : F.Fin n → F.Fin a) (x : Word n)
  → Milnor.renameSlots ren .fst (Tensor.value a n slot x) ≡ Tensor.value b n (λ i → ren (slot i)) x
rename a b ren zero slot tt = IsCommRingHom.pres1 (Milnor.renameSlots ren .snd)
rename a b ren (suc n) slot ((j , t) , x) = IsCommRingHom.pres· (Milnor.renameSlots ren .snd) _ _
  ∙ cong₂ (Filtration.Construction.R._·_ b) (MC.Renaming.binary-image a b ren (slot F.zero , j) t)
      (rename a b ren n (λ i → slot (F.suc i)) x)

poly-append : (n m : ℕ) (x : Word n) (y : Word m) →
  Concat.concatenate n m (poly n x) (poly m y) ≡ poly (n + m) (append n m x y)
poly-append n m x y = cong₂ (Filtration.Construction.R._·_ (n + m))
    (rename n (n + m) (Concat.left n m) n (λ s → s) x) (rename m (n + m) (Concat.right n m) m (λ s → s) y)
  ∙ cong (Filtration.Construction.P.monomial-value (n + m)) (sym (Tensor.appended (n + m) n m (λ s → s) x y))

module Rectangle (g b : ℕ) where
  private
    rank = g · b
    module P = Flat.Rectangle g b

  coordinates : F.Fin rank → Cell
  coordinates i = F.toℕ (invEq P.indices i .fst) , F.toℕ (invEq P.indices i .snd)
  expand : (q : ℕ) → Atomic.Construction.Word rank q → Word q
  expand zero tt = tt
  expand (suc q) (i , v) = coordinates i , expand q v

  private
    inj : (i j : F.Fin g) (k l : F.Fin b) → P.indices .fst (i , k) ≡ P.indices .fst (j , l)
      → (i , k) ≡ (j , l)
    inj i j k l e = sym (retEq P.indices (i , k)) ∙ cong (invEq P.indices) e ∙ retEq P.indices (j , l)
    row = Meas.Construction.row g b
    on-row : (j : F.Fin g) (k : F.Fin b) → row (P.indices .fst (j , k)) j ≡ Bits.singleton k
    on-row j k = Flat.mask-ext b _ _ λ l → P.lookup-unpack _ j l
      ∙ cong (λ z → Flat.lookup rank z (P.indices .fst (j , l))) (Meas.atom-singleton rank (P.indices .fst (j , k))) ∙ cases l (FP.discreteFin k l)
      where
      cases : (l : F.Fin b) → Dec (k ≡ l) → Flat.lookup rank (Bits.singleton (P.indices .fst (j , k))) (P.indices .fst (j , l))
        ≡ Flat.lookup b (Bits.singleton k) l
      cases l (yes e) = cong (λ h → Flat.lookup rank (Bits.singleton (P.indices .fst (j , k))) (P.indices .fst (j , h))) (sym e)
        ∙ Meas.singleton-here rank _ ∙ sym (Meas.singleton-here b k) ∙ cong (Flat.lookup b (Bits.singleton k)) e
      cases l (no neq) = Meas.singleton-away rank _ _ (λ eq → neq (cong snd (inj j j k l eq))) ∙ sym (Meas.singleton-away b k l neq)
    off-row : (j i : F.Fin g) (k : F.Fin b) → ¬ (i ≡ j) → row (P.indices .fst (j , k)) i ≡ Bits.emptyMask b
    off-row j i k neq = Flat.all-false-empty b _ λ l → P.lookup-unpack _ i l
      ∙ cong (λ z → Flat.lookup rank z (P.indices .fst (i , l))) (Meas.atom-singleton rank (P.indices .fst (j , k)))
      ∙ Meas.singleton-away rank _ _ (λ eq → neq (sym (cong fst (inj j i k l eq))))

  row-pair : (arity : ℕ) (s : F.Fin arity) (j : F.Fin g) (t : F.Fin b)
    → Rect.Construction.encodeRow arity g b s (row (P.indices .fst (j , t))) ≡ Tensor.cell arity s (F.toℕ j , F.toℕ t)
  row-pair arity s j t = Tensor.prod-single arity g j factors
      (λ i ne → cong (Weight.Construction.M.power arity FC.⟦ s , F.toℕ i ⟧)
        (cong Bits.bitValue (off-row j i t ne) ∙ Bits.empty-value b))
    ∙ cong (Weight.Construction.M.power arity FC.⟦ s , F.toℕ j ⟧)
        (cong Bits.bitValue (on-row j t) ∙ Bits.singleton-value t)
    where factors = λ i → Weight.Construction.M.power arity FC.⟦ s , F.toℕ i ⟧ (Bits.bitValue (row (P.indices .fst (j , t)) i))

  row-image : (arity : ℕ) (s : F.Fin arity) (i : F.Fin rank)
    → Rect.Construction.encodeRow arity g b s (row i) ≡ Tensor.cell arity s (coordinates i)
  row-image arity s i = cong (λ u → Rect.Construction.encodeRow arity g b s (row u)) (sym (secEq P.indices i))
    ∙ row-pair arity s (invEq P.indices i .fst) (invEq P.indices i .snd)

  mono-word : (arity q : ℕ) (slots : F.Fin q → F.Fin arity) (u : Atomic.Construction.Word rank q)
    → Rec.Construction.productFin arity q (λ s → Rect.Construction.encodeRow arity g b (slots s)
       (Words.Construction.At.rows g b q (Atomic.Construction.factors rank q u) s))
      ≡ Tensor.monomial arity q slots (expand q u)
  mono-word arity zero slots tt = refl
  mono-word arity (suc q) slots (i , u) = cong₂ FC._·_ (row-image arity (slots F.zero) i)
    (mono-word arity q (λ j → slots (F.suc j)) u)

  polynomial : (q : ℕ) (u : Atomic.Construction.Word rank q)
    → Filtration.Construction.P.monomial-value q
        (Words.Construction.At.encode g b q (Atomic.Construction.factors rank q u)) ≡ poly q (expand q u)
  polynomial q u = cong (Filtration.Construction.P.monomial-value q) (mono-word q q (λ s → s) u)
