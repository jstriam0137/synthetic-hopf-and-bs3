{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaAxesMark where

-- Stabilization on every coordinate of the fourteenth diagonal
-- through S¹⁵. The C₄ direction at S⁷ hits κ. At S⁸ the
-- octonionic summand supplies σ². These generators persist upstairs.
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Prelude

import Cubical.Data.Empty as Empty
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_) renaming (zero to zeroℕ)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.Data.Sum as Sum
open import Cubical.Relation.Nullary using (¬_)

import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')

open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; idGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)

open import ChosenCharts using (C; _⊕_)
open import MarkedSeventh using (seventh-stem)
import SpectrumCharts as Spectrum
open import StemSeven.Cyclic120 using (module Chart)
import SuspendedExtensionFactor as Extension
open import SuspensionComposition using (iterate) renaming (S to sphere)
open import ThreeByThree using (send; Period)

import EightFourChart as Shape
import FifteenSquareMark as Last
import FourteenBinary as StableProof
import FourteenFromNine
import FourteenHopfChoice as HopfRead
import FourteenNuTorsion
open import FourteenOctonionKernel using (σ²₉) renaming (injective to seven-injective)
import FourteenSpectrumMarks as Marks
open import FourteenStable using (κ; σ²; exponent)
open import FourteenthCorrection using (E₁₁; E₁₂; A₁₂; A₁₃; killed)
open import FourteenthDescent using (Stable; rise; from-eight)
import FourteenthHopfAxis as Hopf
open import FourteenthOctonion using (A₇; from-seven; top) renaming (post to by-σ; mark to square-mark)
import FourteenthUpper
open import FourteenTopAxes using (A₁₄; E₁₅; stabilizes)
open import FourteenTwelfthSplit using (A₁₀)
import FourteenUpperComplete as Upper
import KappaStabilization
import NuEightAction
import OctonionicSplitting as Oct
import SevenBinaryBound as Binary
open import SevenBinaryChart using (first)
import SevenBinaryHopf
import SevenRestriction as Restriction
import SevenTernaryMark
import TodaSuspendedPeriod

open IsGroupHom

-- Maps out of products of cyclic groups are determined by their
-- values on the axes. The target need not be abelian.
module Read (G : Group₀) where
  private module T = GroupStr (snd G)
  times : fst G → {n : ℕ} → Fin n → fst G
  times x i = pos (fst i) ℤ[ G ]· x

  module Pair {A B : Group₀} (f : GroupHom (A ⊕ B) G) where
    private
      module L = GroupStr (snd A)
      module R = GroupStr (snd B)
      i : GroupHom A (A ⊕ B)
      i = (λ x → x , R.1g) , makeIsGroupHom (λ _ _ → ≡-× refl (sym (R.·IdR _)))
      j : GroupHom B (A ⊕ B)
      j = (λ y → L.1g , y) , makeIsGroupHom (λ _ _ → ≡-× (sym (L.·IdR _)) refl)
    left = compGroupHom i f
    right = compGroupHom j f
    abstract
      formula : (x : fst A) (y : fst B) →
        fst f (x , y) ≡ fst left x T.· fst right y
      formula x y = cong (fst f) (≡-× (sym (L.·IdR _)) (sym (R.·IdL _)))
        ∙ pres· (snd f) (x , R.1g) (L.1g , y)

  abstract
    cyclic : (k : ℕ) (f : GroupHom (C (2 + k)) G) (x : fst G) → fst f fone ≡ x →
      (i : Fin (2 + k)) → fst f i ≡ times x i
    cyclic k f x t i = cong (fst f) (sym (V.generates i))
      ∙ homPresℤ· f V.generator (pos (fst i)) ∙ cong (λ z → times z i)
        (cong (fst f) (sym (L.·IdR _) ∙ V.generates fone) ∙ t)
      where
      module V = Chart (suc k) (C (2 + k)) idGroupEquiv
      module L = GroupStr (snd (C (2 + k)))

    trivial : (k : ℕ) (f : GroupHom (C (2 + k)) G) → isInKer f fone →
      (i : Fin (2 + k)) → isInKer f i
    trivial k f t i = cyclic k f T.1g t i ∙ rUnitℤ· G (pos (fst i))

    two : (k m : ℕ) (f : GroupHom (C (2 + k) ⊕ C (2 + m)) G) (x y : fst G) →
      fst f (fone , fzero) ≡ x → fst f (fzero , fone) ≡ y →
      (z : fst (C (2 + k) ⊕ C (2 + m))) → fst f z ≡ times x (fst z) T.· times y (snd z)
    two k m f x y p q (i , j) = Pair.formula f i j ∙ cong₂ T._·_
      (cyclic k (Pair.left f) x p i) (cyclic m (Pair.right f) y q j)

    drop-first : (k : ℕ) {B : Group₀} (f : GroupHom (C (2 + k) ⊕ B) G) →
      isInKer f (fone , GroupStr.1g (snd B)) →
      (z : fst (C (2 + k) ⊕ B)) → fst f z ≡ fst f (fzero , snd z)
    drop-first k f p (i , j) = Pair.formula f i j
      ∙ cong (T._· fst (Pair.right f) j) (trivial k (Pair.left f) p i) ∙ T.·IdL _

    drop-last : (k : ℕ) {A : Group₀} (f : GroupHom (A ⊕ C (2 + k)) G) →
      isInKer f (GroupStr.1g (snd A) , fone) →
      (z : fst (A ⊕ C (2 + k))) → fst f z ≡ fst f (fst z , fzero)
    drop-last k f p (i , j) = Pair.formula f i j
      ∙ cong (fst (Pair.left f) i T.·_) (trivial k (Pair.right f) p j) ∙ T.·IdR _

-- A map from C₂ₙ ⊕ C₂ into a group of exponent two reads only
-- the second coordinate on classes killed by n.
module ShortAxis {A B : Group₀} (n k : ℕ) (size : suc n · 2 ≡ suc k)
  (e : GroupEquiv (C (suc k) ⊕ C 2) A) (f : GroupHom A B)
  (two : (z : fst B) → Period 2 B z) where
  private
    P = C (suc k) ⊕ C 2
    Lin = C (suc k)
    module V = Chart k Lin idGroupEquiv
    module L = GroupStr (snd Lin)
    module D = GroupStr (snd (C 2))
    module R = GroupStr (snd B)
    project : GroupHom P Lin
    project = fst , makeIsGroupHom (λ _ _ → refl)
    insert : GroupHom Lin P
    insert = (λ i → i , fzero) , makeIsGroupHom (λ _ _ → refl)
    a = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) project
    h = compGroupHom (GroupEquiv→GroupHom e) f
    b = compGroupHom insert h
    axis : Fin 2 → fst B
    axis i = fst h (fzero , i)

  abstract
    reads : (x : fst A) → Period (suc n) A x → fst f x ≡ axis (snd (invEq (fst e) x))
    reads x t = let i , j = invEq (fst e) x
                    z , p = V.divide n 2 size i (send {n = suc n} a x t)
      in cong (fst f) (sym (secEq (fst e) x))
      ∙ cong (fst h) (≡-× (sym (L.·IdR i)) (sym (D.·IdL j)))
      ∙ pres· (snd h) (i , fzero) (fzero , j)
      ∙ cong (R._· axis j) (cong (fst b) (sym p) ∙ homPresℤ· b z (pos 2) ∙ two (fst b z))
      ∙ R.·IdL (axis j)

    second : (x : fst A) → Period (suc n) A x → ¬ isInKer f x →
      fst f (fst (fst e) (fzero , fone)) ≡ fst f x
    second x t live = ℤ/2-elim {A = λ j → fst f x ≡ axis j → axis fone ≡ fst f x}
      (λ p → Empty.rec (live (p ∙ pres1 (snd h)))) sym (snd (invEq (fst e) x)) (reads x t)

-- Below the octonionic sphere the image is zero.
module Lower where
  abstract
    six : (x : fst (π'Gr 19 (S₊∙ 6))) → isInKer (iterate 19 5 10) x
    six x = PT.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ FourteenStable.vanishes v })
      (FourteenthUpper.descend-six x)

    five : (x : fst (π'Gr 18 (S₊∙ 5))) → isInKer (iterate 18 4 11) x
    five = FourteenStable.vanishes

    four : (x : fst (π'Gr 17 (S₊∙ 4))) → isInKer (iterate 17 3 12) x
    four x = five (fst (iterate 17 3 1) x)

    three : (x : fst (π'Gr 16 (S₊∙ 3))) → isInKer (iterate 16 2 13) x
    three x = five (fst (iterate 16 2 2) x)

    two : (x : fst (π'Gr 15 (S₊∙ 2))) → isInKer (iterate 15 1 14) x
    two x = five (fst (iterate 15 1 3) x)

    one : (x : fst (π'Gr 14 (S₊∙ 1))) → isInKer (iterate 14 0 15) x
    one x = five (fst (iterate 14 0 4) x)

-- The upper two charts are independent of the initial choice.
up₁₀ = iterate 23 9 6
up₁₁ = iterate 24 10 5
up₁₂ = iterate 25 11 4
up₁₃ = iterate 26 12 3
up₁₄ = iterate 27 13 2

module Marked (c : FourteenFromNine.Choice) where
  private
    module N = FourteenFromNine.From c
    module D = N.Integral SevenTernaryMark.chart
    module M = KappaStabilization.Marked c
    module G = GroupStr (snd Stable)
    module V = GroupStr (snd A₇)
    module W = GroupStr (snd A₁₂)
    module Q = ShortAxis 7 15 refl N.twenty-four-ten up₁₀ exponent
    module R = ShortAxis 3 7 refl Upper.twenty-eight-fourteen up₁₄ exponent

    abstract
      binary : (i : fst (C 8 ⊕ C 4)) → fst (fst D.twenty-one-seven) (i , fzero) ≡
        fst (fst (fst N.Seven.chart) i)
      binary i = cong (fst (fst (fst N.Seven.chart) i) V.·_)
        (cong fst (pres1 (snd SevenTernaryMark.chart))) ∙ V.·IdR _

      eight-formula : (i : Fin 240) (j : fst ((C 8 ⊕ C 4) ⊕ C 3)) →
        fst from-eight (fst (fst D.twenty-two-eight) (i , j)) ≡
          fst top (fst (fst (seventh-stem 6)) i) G.· fst from-seven (fst (fst D.twenty-one-seven) j)
      eight-formula i j = cong (fst from-eight)
        (Oct.formula 20 (fst (fst (seventh-stem 6)) i) (fst (fst D.twenty-one-seven) j))
        ∙ pres· (snd from-eight) (fst by-σ (fst (fst (seventh-stem 6)) i))
          (fst (iterate 20 6 1) (fst (fst D.twenty-one-seven) j))

      section : (j : fst ((C 8 ⊕ C 4) ⊕ C 3)) →
        fst from-eight (fst (fst D.twenty-two-eight) (fzero , j)) ≡
          fst from-seven (fst (fst D.twenty-one-seven) j)
      section j = eight-formula fzero j
        ∙ cong (G._· fst from-seven (fst (fst D.twenty-one-seven) j))
          (cong (fst top) (pres1 (snd (seventh-stem 6))) ∙ pres1 (snd top))
        ∙ G.·IdL _

      twelve-section : (x : fst A₁₃) → fst E₁₂ (fst (fst Upper.twelve-equiv) (fzero , x)) ≡ x
      twelve-section x = cong (fst E₁₂) (W.·IdL (fst E₁₁ (invEq (fst Upper.passage) x)))
        ∙ secEq (fst Upper.passage) x

  module Kappa where
    abstract
      seven : fst from-seven (fst (fst D.twenty-one-seven) ((fzero , fone) , fzero)) ≡ κ
      seven = cong (fst from-seven) (binary (fzero , fone) ∙ cong fst N.Seven.second-mark) ∙ M.seven

      eight : fst from-eight (fst (fst D.twenty-two-eight)
        (fzero , (fzero , fone) , fzero)) ≡ κ
      eight = section ((fzero , fone) , fzero) ∙ seven

      nine : fst rise (fst (fst N.twenty-three-nine) (fzero , fone)) ≡ κ
      nine = M.nine

      ten : fst up₁₀ (fst (fst N.twenty-four-ten) (fzero , fone)) ≡ κ
      ten = Q.second (fst v (fzero , fone)) (send {n = 8} v (fzero , fone) refl)
        (λ t → StableProof.nonzero (sym nine ∙ t)) ∙ nine
        where
        v : GroupHom (C 16 ⊕ C 4) A₁₀
        v = compGroupHom (GroupEquiv→GroupHom N.twenty-three-nine) (iterate 22 8 1)

      eleven : fst up₁₁ (fst (fst N.twenty-five-eleven) (fzero , fone)) ≡ κ
      eleven = ten

      thirteen : fst up₁₃ (fst (fst N.twenty-seven-thirteen) (fzero , fone)) ≡ κ
      thirteen = eleven

      twelve : fst up₁₂ (fst (fst N.twenty-six-twelve) (fzero , fzero , fone)) ≡ κ
      twelve = cong (fst up₁₃) (twelve-section (fst (fst N.twenty-seven-thirteen) (fzero , fone)))
        ∙ thirteen

      fourteen : fst up₁₄ (fst (fst Upper.twenty-eight-fourteen) (fzero , fone)) ≡ κ
      fourteen = R.second (fst v (fzero , fone)) (send {n = 4} v (fzero , fone) refl)
        (λ t → StableProof.nonzero (sym thirteen ∙ t)) ∙ thirteen
        where
        v : GroupHom (C 16 ⊕ C 2) A₁₄
        v = compGroupHom (GroupEquiv→GroupHom N.twenty-seven-thirteen) (iterate 26 12 1)

      fifteen : fst E₁₅ (fst (fst Upper.twenty-nine-fifteen) (fzero , fone)) ≡ κ
      fifteen = cong (fst E₁₅) (sym Upper.compatible) ∙ fourteen

  module Square where
    abstract
      eight : fst from-eight (fst (fst D.twenty-two-eight)
        (fone , (fzero , fzero) , fzero)) ≡ σ²
      eight = eight-formula fone ((fzero , fzero) , fzero)
        ∙ cong₂ G._·_ square-mark
          (cong (fst from-seven) (pres1 (snd D.twenty-one-seven)) ∙ pres1 (snd from-seven))
        ∙ G.·IdR _

      nine : fst rise (fst (fst N.twenty-three-nine) (fone , fzero)) ≡ σ²
      nine = cong (fst rise) (snd N.marked-nine) ∙ square-mark

      ten : fst up₁₀ (fst (fst N.twenty-four-ten) (fone , fzero)) ≡ σ²
      ten = cong (fst up₁₀) (snd N.marked-ten) ∙ square-mark

      eleven : fst up₁₁ (fst (fst N.twenty-five-eleven) (fone , fzero)) ≡ σ²
      eleven = ten

      thirteen : fst up₁₃ (fst (fst N.twenty-seven-thirteen) (fone , fzero)) ≡ σ²
      thirteen = eleven

      twelve : fst up₁₂ (fst (fst N.twenty-six-twelve) (fzero , fone , fzero)) ≡ σ²
      twelve = cong (fst up₁₃) (twelve-section (fst (fst N.twenty-seven-thirteen) (fone , fzero)))
        ∙ thirteen

      fourteen : fst up₁₄ (fst (fst Upper.twenty-eight-fourteen) (fone , fzero)) ≡ σ²
      fourteen = cong (fst up₁₄) Upper.marked-fourteen ∙ stabilizes

      fifteen : fst E₁₅ (fst (fst Upper.twenty-nine-fifteen) (fone , fzero)) ≡ σ²
      fifteen = cong (fst E₁₅) Upper.marked-fifteen ∙ stabilizes

  abstract
    first-seven : fst from-seven (fst (fst D.twenty-one-seven) ((fone , fzero) , fzero)) ≡ 1π' 30
    first-seven = cong (fst from-seven) (binary (fone , fzero) ∙ cong fst N.Seven.first-mark)
      ∙ homPresℤ· from-seven Hopf.axis (pos 3) ∙ cong (pos 3 ℤ[ Stable ]·_) Hopf.killed
      ∙ rUnitℤ· Stable (pos 3)

    odd-seven : fst from-seven (fst (fst D.twenty-one-seven) ((fzero , fzero) , fone)) ≡ 1π' 30
    odd-seven = let y = fst from-seven (fst (fst D.twenty-one-seven) ((fzero , fzero) , fone)) in
      sym (cong (y G.·_) (exponent y) ∙ G.·IdR y)
      ∙ send {n = 3} (compGroupHom (GroupEquiv→GroupHom D.twenty-one-seven) from-seven)
        ((fzero , fzero) , fone) refl

    first-eight : fst from-eight (fst (fst D.twenty-two-eight)
      (fzero , (fone , fzero) , fzero)) ≡ 1π' 30
    first-eight = section ((fone , fzero) , fzero) ∙ first-seven

    odd-eight : fst from-eight (fst (fst D.twenty-two-eight)
      (fzero , (fzero , fzero) , fone)) ≡ 1π' 30
    odd-eight = section ((fzero , fzero) , fone) ∙ odd-seven

    whitehead : fst up₁₂ (fst (fst N.twenty-six-twelve) (fone , fzero , fzero)) ≡ 1π' 30
    whitehead = cong (fst up₁₂)
      (cong (λ y → fst (fst Upper.twelve-equiv) (fone , y)) (pres1 (snd N.twenty-seven-thirteen))
        ∙ Upper.marked-twelve) ∙ cong (fst up₁₃) killed ∙ pres1 (snd up₁₃)

  -- The whole homomorphism in each of the chosen coordinates.
  module Formula where
    private
      module L = Read Stable
      open L using (times)
      evaluate : {A B : Group₀} → GroupEquiv A B → GroupHom B Stable → GroupHom A Stable
      evaluate e = compGroupHom (GroupEquiv→GroupHom e)

    χ₇ = evaluate D.twenty-one-seven from-seven
    χ₈ = evaluate D.twenty-two-eight from-eight
    χ₉ = evaluate N.twenty-three-nine rise
    χ₁₀ = evaluate N.twenty-four-ten up₁₀
    χ₁₁ = evaluate N.twenty-five-eleven up₁₁
    χ₁₂ = evaluate N.twenty-six-twelve up₁₂
    χ₁₃ = evaluate N.twenty-seven-thirteen up₁₃
    χ₁₄ = evaluate Upper.twenty-eight-fourteen up₁₄
    χ₁₅ = evaluate Upper.twenty-nine-fifteen E₁₅

    pair : {a b : ℕ} → Fin a × Fin b → fst Stable
    pair (i , j) = times σ² i G.· times κ j

    abstract
      seven : (z : fst ((C 8 ⊕ C 4) ⊕ C 3)) → fst χ₇ z ≡ times κ (snd (fst z))
      seven z = L.drop-last 1 χ₇ odd-seven z
        ∙ L.drop-first 6 (L.Pair.left χ₇) first-seven (fst z)
        ∙ L.cyclic 2 (L.Pair.right (L.Pair.left χ₇)) κ Kappa.seven (snd (fst z))

      eight : (z : fst (C 240 ⊕ ((C 8 ⊕ C 4) ⊕ C 3))) →
        fst χ₈ z ≡ times σ² (fst z) G.· times κ (snd (fst (snd z)))
      eight (i , j) = eight-formula i j
        ∙ cong₂ G._·_ (L.cyclic 238 (evaluate (seventh-stem 6) top) σ² square-mark i) (seven j)

      nine : (z : fst (C 16 ⊕ C 4)) → fst χ₉ z ≡ pair z
      nine = L.two 14 2 χ₉ σ² κ Square.nine Kappa.nine

      ten : (z : fst (C 16 ⊕ C 2)) → fst χ₁₀ z ≡ pair z
      ten = L.two 14 0 χ₁₀ σ² κ Square.ten Kappa.ten

      eleven : (z : fst (C 16 ⊕ C 2)) → fst χ₁₁ z ≡ pair z
      eleven = ten

      thirteen : (z : fst (C 16 ⊕ C 2)) → fst χ₁₃ z ≡ pair z
      thirteen = eleven

      twelve : (z : fst (C 12 ⊕ (C 16 ⊕ C 2))) → fst χ₁₂ z ≡ pair (snd z)
      twelve z = L.drop-first 10 χ₁₂ whitehead z
        ∙ cong (fst up₁₃) (twelve-section (fst (fst N.twenty-seven-thirteen) (snd z)))
        ∙ thirteen (snd z)

      fourteen : (z : fst (C 8 ⊕ C 2)) → fst χ₁₄ z ≡ pair z
      fourteen = L.two 6 0 χ₁₄ σ² κ Square.fourteen Kappa.fourteen

      fifteen : (z : fst (C 4 ⊕ C 2)) → fst χ₁₅ z ≡ pair z
      fifteen = L.two 2 0 χ₁₅ σ² κ Square.fifteen Kappa.fifteen
