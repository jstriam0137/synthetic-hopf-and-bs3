{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFifthSuspension where

-- A basis compatible with E₅. In these coordinates the binary
-- suspension forgets precisely the first bit and its image is the
-- full plane of involutions. The last vector remains ν₅κ₈ν₂₂.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module BinaryPlaneProjection where
  -- For a surjection from a binary three-space onto a marked plane,
  -- choose a compatible ordered basis, preserving a given lift of the
  -- last vector. The first vector is the unique nonzero kernel element.
  open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
  open import Cubical.Data.Fin.Properties using (pigeonhole; discreteFin)
  open import Cubical.Relation.Nullary using (¬_; Discrete; EquivPresDiscrete)
  import Cubical.HITs.PropositionalTruncation as T
  import SelectedFinite
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import StemSeven.TorsionTransfer using (Comm)
  open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
  open import OrderedBinaryBasis using (positions)
  open import FiniteBinaryAxes using (module Full)
  open import BinaryFlagChart using (Bit; Plane; Triple; Two; Outside; module Over)
  import TwoCyclicMarks
  open IsGroupHom

  a b : fst Plane
  a = fone , fzero
  b = fzero , fone

  module Along {G : Group₀} (c : Comm G) (two : Two G)
    (table : Fin 8 ≃ fst G) (f : GroupHom G Plane)
    (hit : isInIm f a) (v : fst G) (mark : fst f v ≡ b) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd Plane)
      module V = GroupTheory G
      module U = Over {G} c two
      test : Discrete (fst Plane)
      test = EquivPresDiscrete (positions 1) discreteFin

      abstract
        choose : Σ[ x ∈ fst G ] fst f x ≡ a
        choose = SelectedFinite.At.choose (λ x → fst f x ≡ a) (λ x → test (fst f x) a) table hit

        kernel : Σ[ x ∈ fst G ] Σ[ _ ∈ isInKer f x ] ¬ (x ≡ A.1g)
        kernel = let
          code = λ i → invEq (positions 1) (fst f (fst table i))
          i , j , diff , e = pigeonhole {m = 4} {n = 8} (3 , refl) code
          x = fst table i
          y = fst table j
          q = sym (secEq (positions 1) (fst f x))
            ∙ cong (fst (positions 1)) e ∙ secEq (positions 1) (fst f y)
          in x A.· A.inv y ,
            (pres· (snd f) x _ ∙ cong₂ B._·_ q (presinv (snd f) y) ∙ B.·InvR _) ,
            λ t → diff (sym (retEq table i) ∙ cong (invEq table)
              (V.·CancelR (A.inv y) (t ∙ sym (A.·InvR _))) ∙ retEq table j)

    u = fst choose
    k = fst kernel
    private
      module Y = U.Adjoin u (U.line v)
      module Z = U.Adjoin k Y.g

      abstract
        section : (x : fst Plane) → fst f (fst Y.g x) ≡ x
        section = TwoCyclicMarks.Pair.agree 1 1 (compGroupHom Y.g f)
          idGroupHom (cong (fst f) Y.first ∙ snd choose)
          (cong (fst f) (Y.rest fone) ∙ mark)

        mono : isInjective Y.g
        mono x p = sym (section x) ∙ cong (fst f) p ∙ pres1 (snd f)

        outside : Outside Y.g k
        outside x p = snd (snd kernel)
          (p ∙ cong (fst Y.g) (sym (section x) ∙ cong (fst f) (sym p) ∙ fst (snd kernel)) ∙ pres1 (snd Y.g))

        inject : isInjective Z.g
        inject = Z.injects Y.g outside (λ x → T.∣ x , refl ∣₁) mono

    chart : GroupEquiv Triple G
    chart = Full.chart 8 (positions 2) (equivalence-bound table (fin-bound 8)) Z.g inject

    abstract
      first : fst (fst chart) (fone , B.1g) ≡ k
      first = Z.first

      second : fst (fst chart) (fzero , a) ≡ u
      second = Z.rest a ∙ Y.first

      third : fst (fst chart) (fzero , b) ≡ v
      third = Z.rest b ∙ Y.rest fone

      reads : (x : fst Triple) → fst f (fst (fst chart) x) ≡ snd x
      reads (i , t) = pres· (snd f) (fst (U.line k) i) (fst Y.g t)
        ∙ cong₂ B._·_
          (ℤ/2-elim {A = λ j → isInKer f (fst (U.line k) j)} (pres1 (snd f)) (fst (snd kernel)) i)
          (section t) ∙ B.·IdL _

private module PlaneInChart where
  -- Compute a homomorphism on a binary plane in cyclic-product
  -- coordinates from just its two values on the ordered axes.
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim; ℤ/2-rec)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import BinaryFlagChart using (Bit; Plane)
  open IsGroupHom

  module Axis (m : ℕ) where
    D = ℤGroup/ (2 + m)
    private
      module A = GroupStr (snd D)
      module V = Chart (suc m) D idGroupEquiv

    abstract
      read : {G : Group₀} (f : GroupHom D G) (i : fst D) →
        fst f i ≡ pos (fst i) ℤ[ G ]· fst f fone
      read {G} f i = cong (fst f) (sym (V.generates i))
        ∙ homPresℤ· f V.generator (pos (fst i)) ∙ cong (pos (fst i) ℤ[ G ]·_)
           (cong (fst f) (sym (A.·IdR V.generator) ∙ V.generates fone))

      along : {G : Group₀} (f : GroupHom Bit G) (g : GroupHom D G)
        (i : fst D) → fst f fone ≡ pos (fst i) ℤ[ G ]· fst g fone →
        (b : fst Bit) → fst f b ≡ fst g (ℤ/2-rec fzero i b)
      along f g i p = ℤ/2-elim {A = λ b → fst f b ≡ fst g (ℤ/2-rec fzero i b)}
        (pres1 (snd f) ∙ sym (pres1 (snd g))) (p ∙ sym (read g i))

  module Pair {A B G : Group₀} (f : GroupHom (DirProd A B) G) where
    private
      module U = GroupStr (snd A)
      module V = GroupStr (snd B)
      module W = GroupStr (snd G)
    left : GroupHom A G
    left = compGroupHom ((λ u → u , V.1g) , makeIsGroupHom (λ _ _ → ≡-× refl (sym (V.·IdL _)))) f
    right : GroupHom B G
    right = compGroupHom ((λ v → U.1g , v) , makeIsGroupHom (λ _ _ → ≡-× (sym (U.·IdL _)) refl)) f
    abstract
      both : (a : fst A) (b : fst B) → fst f (a , b) ≡ fst left a W.· fst right b
      both a b = cong (fst f) (≡-× (sym (U.·IdR _)) (sym (V.·IdL _)))
        ∙ pres· (snd f) (a , V.1g) (U.1g , b)

  module On (m n : ℕ) (i : Fin (2 + m)) (j : Fin (2 + n)) where
    M = DirProd (Axis.D m) (Axis.D n)
    embed : fst Plane → fst M
    embed (u , v) = ℤ/2-rec fzero i u , ℤ/2-rec fzero j v
    abstract
      agrees : {G : Group₀} (f : GroupHom Plane G) (g : GroupHom M G) →
        fst f (fone , fzero) ≡ pos (fst i) ℤ[ G ]· fst g (fone , fzero) →
        fst f (fzero , fone) ≡ pos (fst j) ℤ[ G ]· fst g (fzero , fone) →
        (w : fst Plane) → fst f w ≡ fst g (embed w)
      agrees {G} f g p q (u , v) = Pair.both f u v ∙ cong₂ (GroupStr._·_ (snd G))
        (Axis.along m (Pair.left f) (Pair.left g) i p u)
        (Axis.along n (Pair.right f) (Pair.right g) j q v)
        ∙ sym (Pair.both g _ _)

open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import BinaryFlagChart using (Plane; Triple)
open BinaryPlaneProjection using (module Along; a; b)
open import TwentySixthExact using (A₅; A₆; c₅; E₅)
open import TwentySixthChart using (long; Model; Binary)
import TwentySixthDoubles as D

open import TwentyLowerResults using (Fifth; module Five)
open import TwentyLowerMarked using (v)
open import TwentySixthInvolutions using (module B; module C; f; hit; chart; first; second)
import ProductInvolutionPlane as P
import TwentyLowFactors
import TwentyFourthSquare as W
open IsGroupHom

private
  module A = P.Along {A₅} c₅
  project = compGroupHom f (GroupEquiv→GroupHom (invGroupEquiv chart))
  abstract
    one : isInIm project a
    one = T.map (λ { (z , p) → z , cong (invEq (fst chart)) (p ∙ sym first)
      ∙ retEq (fst chart) a }) hit

    two : fst project v ≡ b
    two = cong (invEq (fst chart)) (kerGroup≡ C.scale refl ∙ sym second)
      ∙ retEq (fst chart) b

module Basis = Along A.comm A.two Five.Selection.equiv project one v two
module Integral = TwentyLowFactors.F₅.With Five.period Basis.chart
open Integral public using () renaming (table to twenty-five-five)

abstract
  suspension : (u : fst Triple) →
    fst E₅ (fst (fst twenty-five-five) (u , fzero)) ≡ fst (fst (fst chart) (snd u))
  suspension u = cong (fst E₅) (Integral.binary u)
    ∙ cong fst (sym (secEq (fst chart) (fst f (fst (fst Basis.chart) u)))
      ∙ cong (fst (fst chart)) (Basis.reads u))

  kernel : isInKer E₅ (fst (fst twenty-five-five) ((fone , fzero , fzero) , fzero))
  kernel = suspension (fone , fzero , fzero) ∙ cong fst (pres1 (snd chart))

  boundary : fst E₅ (fst (fst twenty-five-five) ((fzero , a) , fzero)) ≡ pos 16 ℤ[ A₆ ]· long
  boundary = suspension (fzero , a) ∙ cong fst first

  last : fst (fst twenty-five-five) ((fzero , b) , fzero) ≡ W.five
  last = Integral.binary (fzero , b) ∙ cong fst Basis.third

-- On the full binary axes (a,b,c) is sent to (16b,2c).
module Coordinates = PlaneInChart.On 30 2 (16 , tt) (2 , tt)
E : fst Triple → fst Model
E (a , u) = Coordinates.embed u

module With (y : fst A₆) (p : D.half y) where
  module Six = D.Chosen y p
  open Six public using (twenty-six-six)
  private
    at-two : GroupHom C.group A₆
    at-two = fst , makeIsGroupHom (λ _ _ → refl)
    at-all : GroupHom Binary A₆
    at-all = fst , makeIsGroupHom (λ _ _ → refl)
    plane = compGroupHom (GroupEquiv→GroupHom chart) at-two
    full = compGroupHom (GroupEquiv→GroupHom Six.Axes.chart) at-all

    abstract
      value : (w : fst Plane) → fst plane w ≡ fst full (Coordinates.embed w)
      value = Coordinates.agrees plane full
        (cong fst first ∙ cong (pos 16 ℤ[ A₆ ]·_) (sym Six.Axes.first))
        (cong fst second ∙ sym p ∙ cong (pos 2 ℤ[ A₆ ]·_) (sym Six.Axes.second))

  abstract
    formula : (u : fst Triple) →
      fst E₅ (fst (fst twenty-five-five) (u , fzero)) ≡
      fst (fst twenty-six-six) (E u , fzero , fzero , fzero)
    formula u = suspension u ∙ value (snd u) ∙ sym (Six.S.Integral.binary (E u))
