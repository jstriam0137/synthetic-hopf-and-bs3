{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyEtaPrimary where

-- The two readings label exactly enough right null components to
-- specify a Toda value for each representative of the S³ class.
-- The stable component is read relative to any specified half.

open import Cubical.Foundations.Prelude

private module TwentyEtaJoint where
  -- The two tests cut the right ambiguity down to a line after
  -- suspension. Both that line and ker E₉ are killed by ν₆.

  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms

  private module JointKernelLine where
    -- Two successive nonzero tests on a group of order at most eight
    -- leave a single line. The source need not have chosen coordinates.
    open import Cubical.Data.Nat.Base using (ℕ; _·_)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup)
    open import StemThree.FiniteFamilyBound using (Bound)
    open import StemThree.BoundExhaustion using (exhausts)
    import CosetFamilies as F
    import KernelLabels
    open IsGroupHom

    abstract
      halve : {G H : Group₀} (f : GroupHom G H) (m : ℕ) → Bound (2 · m) (fst G) →
        (x : fst G) → ¬ isInKer f x → Bound m (Ker f)
      halve f m small x nz =
        let w , inj = F.Pair.two f x nz
        in KernelLabels.bound f 1 m small ((λ i → fst f (w i)) , inj) (λ i → T.∣ w i , refl ∣₁)

    module At {G H K : Group₀} (f : GroupHom G H) (g : GroupHom G K) (small : Bound 8 (fst G))
      (x y z : fst G) (a : ¬ isInKer f x) (b : isInKer f y) (c : ¬ isInKer g y)
      (d : isInKer f z) (e : isInKer g z) (live : ¬ (z ≡ GroupStr.1g (snd G))) where
      private
        module A = GroupStr (snd G)
        h : GroupHom (kerGroup f) K
        h = (λ t → fst g (fst t)) , makeIsGroupHom λ i j → pres· (snd g) (fst i) (fst j)
        B = kerGroup h
        w : fst B
        w = (z , d) , e
        pair = F.Pair.two (idGroupHom {G = B}) w (λ t → live (cong (λ u → fst (fst u)) t))
        abstract
          two : Bound 2 (fst B)
          two = halve h 2 (halve f 4 small x a) (y , b) c

      abstract
        cases : (v : fst G) → isInKer f v → isInKer g v → T.∥ (v ≡ A.1g) ⊎ (v ≡ z) ∥₁
        cases v p q = T.map (λ { (i , t) → read i t }) (exhausts two (fst pair) (snd pair) ((v , p) , q))
          where
          read : (i : Fin 2) → fst pair i ≡ ((v , p) , q) → (v ≡ A.1g) ⊎ (v ≡ z)
          read (0 , _) t = inl (sym (cong (λ u → fst (fst u)) t))
          read (1 , _) t = inr (sym (cong (λ u → fst (fst u)) t))
          read (2 , ())

  private module TwentyEtaInvisible where
    -- The remaining invisible line is η₁₀ times the generator of
    -- π₂₇(S¹¹). It survives by the ρη² detector and lifts to an
    -- η-product on S⁹, so ν₆ kills its lift.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (≃-×; _×_)
    open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import ThreeByThree using (send; Period)
    open import SuspendedEtaChain using (η₃)
    open import StableStems.Range using (module Stem)
    open import SuspensionComposition using (iterate; raise; module Post)
    open import JoinInterchange using (normalize-many)
    open ST using (∣_∣₂)
    open IsGroupHom

    open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)

    open import Cubical.Data.Fin.Base using (fzero≠fone)
    open import Cubical.Foundations.Equiv using (retEq)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Homotopy.Group.Base using (-π')
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
    open import StableStems.Vanishing using (fourth-stem)
    open import StemSeven.Cyclic120 using (module Chart)
    open import LowProducts using (η; η²; η²·η; ν)
    open import SixteenCanonicalLine using (module Twelve)
    open import SixteenEleven using (module Line; compatible; twenty-seven-eleven)
    open import SixteenMiddle using (projects; twenty-five-nine; base)
    open import SeventeenNineKernel using (X; E₉)
    open import TwentyEtaDetector using (f; g; read; E₈; rise; Y)
    open import TwentySixthRightKernel using (post)
    open import StemThree.TwoPrimaryReadout using (multiply)
    import SixteenEtaInterchange
    import SixteenLeftEta
    import SeventeenMarked as M
    import StemSeven.EtaPre as Pre

    a = π'∘∙Hom 26 (η 7)
    z : fst Y
    z = fst a Line.generator
    t : fst X
    t = fst (π'∘∙Hom 25 (η 6)) (fst (iterate 24 8 1) (fst (fst twenty-five-nine) base))

    private
      module A = SixteenEtaInterchange.At η₃
      module B = GroupTheory (Stem.G 17 27)
      U = π'Gr 26 (S₊∙ 11)
      b = π'∘∙Hom 26 (ν 3)
      d = π'∘∙Hom 26 (ν 2)
      abstract
        alive : ¬ (M.filtration-eight ≡ 1π' 63)
        alive q = fzero≠fone (cong (λ u → fst (snd (snd u))) (sym (
          sym (retEq (fst M.chart) M.k)
          ∙ cong (invEq (fst M.chart)) (M.third ∙ q ∙ sym (pres1 (snd M.chart)))
          ∙ retEq (fst M.chart) _)))

        reaches : fst (iterate 26 9 1) z ≡ fst A.post Twelve.generator
        reaches = Post.natural 26 10 9 (η 7) 1 Line.generator ∙ cong (fst A.post) compatible

        twelve : Period 12 U Line.generator
        twelve = multiply U Line.generator 6 2
          ∙ cong (pos 6 ℤ[ U ]·_) (Chart.period 1 U twenty-seven-eleven Line.generator)
          ∙ rUnitℤ· U (pos 6)

        cube : (w : π' 26 (S₊∙ 10)) →
          fst read (fst a (fst (iterate 25 9 1) w)) ≡
          pos 12 ℤ[ π'Gr 26 (S₊∙ 8) ]· fst b (fst (iterate 25 9 1) w)
        cube = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          let q = Pre.With.At.by u (S₊∙ 8) in
          cong ∣_∣₂ (sym (∘∙-assoc (η² 4) (η 7) (suspMap 25 u)))
          ∙ cong (fst q) (η²·η 3)
          ∙ homPresℤ· q ∣ ν 3 ∣₂ (pos 12)

        vanishes : isInKer read z
        vanishes = cong (fst read) (cong (fst a) (sym projects))
          ∙ cube (fst (iterate 24 8 1) (fst (fst twenty-five-nine) base))
          ∙ cong (pos 12 ℤ[ π'Gr 26 (S₊∙ 8) ]·_) (cong (fst b) projects)
          ∙ send {n = 12} b Line.generator twelve

        upper : (w : fst U) → isInKer d (fst a w)
        upper = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (sym (∘∙-assoc (ν 2) (η 7) u))
          ∙ cong (ST.map (_∘∙ u)) (isContr→isProp (fourth-stem 1) ∣ ν 2 ∘∙ η 7 ∣₂ (1π' 11))
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

        below : (w : π' 26 (S₊∙ 10)) → isInKer post (fst (π'∘∙Hom 25 (η 6)) w)
        below = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (sym (∘∙-assoc (ν 1) (η 6) u))
          ∙ cong (ST.map (_∘∙ u)) (isContr→isProp (fourth-stem 0) ∣ ν 1 ∘∙ η 6 ∣₂ (1π' 10))
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    abstract
      live : ¬ (z ≡ 1π' 27)
      live p = alive (cong (fst A.pre) (sym SixteenLeftEta.image)
        ∙ presinv (snd A.pre) (fst A.up Twelve.generator)
        ∙ cong (-π' 62) (A.swap Twelve.generator ∙ cong (fst A.rise)
          (sym reaches ∙ cong (fst (iterate 26 9 1)) p ∙ pres1 (snd (iterate 26 9 1)))
          ∙ pres1 (snd A.rise)) ∙ B.inv1g)

      first : isInKer f z
      first = cong (fst E₈) vanishes ∙ pres1 (snd E₈)

      second : isInKer g z
      second = cong (fst rise) (upper Line.generator) ∙ pres1 (snd rise)

      suspends : fst E₉ t ≡ z
      suspends = Post.natural 25 9 8 (η 6) 1 (fst (iterate 24 8 1) (fst (fst twenty-five-nine) base))
        ∙ cong (fst a) projects

      killed : isInKer post t
      killed = below (fst (iterate 24 8 1) (fst (fst twenty-five-nine) base))

  private module TwentyEtaKappaNu where
    -- The class E³(κ₇ν₂₁) dies under η² after one more suspension:
    -- the inner η is the suspended involution from S³. In contrast
    -- the ν-image stabilizes to the nonzero κν².
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (≃-×; _×_)
    open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import ThreeByThree using (send; Period)
    open import SuspendedEtaChain using (η₃)
    open import StableStems.Range using (module Stem)
    open import SuspensionComposition using (iterate; raise; module Post)
    open import JoinInterchange using (normalize-many)
    open ST using (∣_∣₂)
    open IsGroupHom

    open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)

    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Relation.Nullary using (¬_)
    open import LowProducts using (η; η²; η·η)
    open import HopfWitnesses using (ν)
    open import SuspensionThrough using (split)
    open import ReadSuspensions using (on-map)
    open import KappaSeven using (κ₇)
    open import TwentyEtaDetector using (f; g; Y)
    open import TwentySixthEntry using (x)
    import IndexedSuspensions as I
    import TwentyFourthSquare as W
    import TwentySixthProduct as Input
    import SeventeenEtaKappa as H
    import KappaNuSquare

    y : fst Y
    y = fst (iterate 23 6 3) W.κ₇ν

    private
      a = π'∘∙Hom 24 (η 6)
      b = π'∘∙Hom 24 (η 7)
      K = π'Gr 20 (S₊∙ 7)
      v = fst (iterate 20 6 4) κ₇
      h = π'∘∙Hom 24 (η² 5)
      post = π'∘∙Hom 27 (η² 5)
      r = raise 22 19 4 (raise 6 3 16 ν)
      j = suspMap 26 r

      abstract
        right : isInKer a (fst (iterate 17 2 7) x)
        right = ST.elim {B = λ u → u ≡ x → isInKer a (fst (iterate 17 2 7) u)}
          (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
          (λ t e → cong (fst a) (on-map 17 2 7 t) ∙ Input.right t e) x refl

        inner : fst b v ≡ fst (iterate 17 2 7) x
        inner = sym (Post.natural 21 7 6 (η 4) 3 (fst (iterate 20 6 1) κ₇))
          ∙ cong (fst (iterate 21 6 3)) (sym H.four)
          ∙ sym (I.Classes.unpack 24 9 _ _ (split 17 2 4 3 x))

        composite : (w : π' 25 (S₊∙ 11)) → fst h w ≡ fst a (fst b w)
        composite = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
          cong (ST.map (_∘∙ z)) (sym (η·η 5)) ∙ cong ∣_∣₂ (∘∙-assoc (η 6) (η 7) z)

        pull : (w : π' 25 (S₊∙ 11)) → fst post (fst (W.By.after 4) w) ≡ ST.map (_∘∙ j) (fst h w)
        pull = ST.elim (λ _ → ST.isSetPathImplicit) λ z → cong ∣_∣₂ (sym (∘∙-assoc (η² 5) z j))

    abstract
      invisible : isInKer f y
      invisible = Post.natural 26 9 7 (η² 4) 1 y
        ∙ cong (fst post) (sym (I.Classes.unpack 27 10 _ _ (split 23 6 3 1 W.κ₇ν))
          ∙ W.By.natural 4 κ₇)
        ∙ pull v ∙ cong (ST.map (_∘∙ j)) (composite v ∙ cong (fst a) inner ∙ right)
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

      detected : ¬ isInKer g y
      detected p = KappaNuSquare.nonzero (sym W.fourth
        ∙ I.Classes.unpack 65 45 _ _ (split 23 3 3 39 W.four)
        ∙ cong (fst (iterate 26 6 39)) (Post.natural 23 6 3 ν 3 W.κ₇ν) ∙ p)

  import Cubical.Data.Sum as Sum
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import SuspensionComposition using (module Post)
  open import SuspensionThrough using (split)
  open import LowProducts using (ν)
  open import SeventeenNineKernel using (X; E₉)
  open import TwentyEtaDetector using (f; g; hit; read; E₈; small; rise; Y)
  open TwentyEtaKappaNu using (y; invisible; detected)
  open TwentyEtaInvisible using (z; t; first; second; live; suspends; killed)
  open import TwentySixthRightKernel using (kernel; post)
  open import TwentySixthRise using (up)
  open import TwentySixthExact using (A₆)
  module Cut = JointKernelLine
  import IndexedSuspensions as I
  open IsGroupHom

  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    module D = GroupStr (snd A₆)
    abstract
      stable : (v : fst X) → fst up (fst post v) ≡ fst g (fst E₉ v)
      stable v = I.Classes.unpack 65 45 _ _ (split 25 5 1 39 (fst post v))
        ∙ cong (fst rise) (Post.natural 25 8 5 (ν 1) 1 v)

      correct : (v : fst X) → fst E₉ v ≡ z → isInKer post v
      correct v p = sym (D.·IdR _) ∙ cong (fst post v D.·_)
        (sym (GroupTheory.inv1g A₆) ∙ cong D.inv (sym killed) ∙ sym (presinv (snd post) t))
        ∙ sym (pres· (snd post) v (A.inv t))
        ∙ kernel _ (pres· (snd E₉) v (A.inv t) ∙ cong₂ B._·_ p
          (presinv (snd E₉) t ∙ cong B.inv suspends) ∙ B.·InvR z)

  abstract
    joint : (v : fst X) → isInKer read (fst E₉ v) → isInKer up (fst post v) → isInKer post v
    joint v p q = T.rec (ST.squash₂ _ _) (λ { (x , a) →
      T.rec (ST.squash₂ _ _) (Sum.rec (kernel v) (correct v))
        (Cut.At.cases f g small x y z a invisible detected first second live (fst E₉ v)
          (cong (fst E₈) p ∙ pres1 (snd E₈)) (sym (stable v) ∙ q)) }) hit

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEquiv; compEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import LowProducts using (η; η²; ν)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentySixthEntry using (x)
open import TwentyBinaryChart using (chart; module P)
open import Cubical.Homotopy.Group.Base using (π'-comm)
import ProjectedHalfLabel
open import TwentySixthProduct using (right)
open import TwentySixthRise using (up)
open import OddSphereFiniteness using (module Odd)
open TwentyEtaJoint using (joint)
open import TwentyEtaDetector using (A; Y; read)
open import SeventeenNineKernel using () renaming (X to Ambiguity; E₉ to E)
open import TwentySixthRightKernel using (post)
open import Cubical.Algebra.Group.Morphisms using (isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import ThreeByThree using (send; Period)
open import KernelLabels using (widen)
open import SeventeenTen using (twenty-seven-ten)
open import PeriodCharts using (both; along) renaming (period to power)
open import BinaryFlagChart using (Bit; Plane; Triple)
open import NineteenExponent using () renaming (A to Target)
import NineteenMarked as Mark
open import NineteenMiddleBinary using (module S₈)

import NineteenSixLeft
import ProjectedTodaDetection as Select
import TwentySixthRise as Rise
import TwentySixthHalf as Source
import TwentyEtaReference as Reference
import ProjectedTodaValue as Value
import Cubical.HITs.PropositionalTruncation as T
open import DyadicScale using (doubles)
open ST using (∣_∣₂)

private
  abstract
    mono : (v : fst X) → Period 2 X v → isInKer P.binary v → v ≡ GroupStr.1g (snd X)
    mono v r k = sym (P.read v T.∣ 1 , doubles X 1 v ∙ r ∣₁)
      ∙ cong (fst P.put) k ∙ IsGroupHom.pres1 (snd P.put)

    order : fst Target ≃ Fin 16
    order = compEquiv (invEquiv (fst Mark.chart)) (isoToEquiv (Iso-Fin×Fin-Fin· {8} {2}))

    two : (x : fst Triple) → Period 2 Triple x
    two = both {Bit} {Plane} 2 (power 1 1) (both {Bit} {Bit} 2 (power 1 1) (power 1 1))

    shorten : (x : fst Y) → isInKer (compGroupHom read S₈.read) x → isInKer read x
    shorten x p = cong fst (S₈.Reader.mono (fst read x ,
      widen A 1 3 (2 , refl) (fst read x)
        (send {n = 2} read x (along 2 twenty-seven-ten two x))) p)

    projected : (v : fst Ambiguity) → isInKer (compGroupHom read S₈.read) (fst E v) →
      isInKer up (fst post v) → isInKer post v
    projected v p = joint v (shorten (fst E v) p)

module Roots = ProjectedHalfLabel.At (π'-comm 64 {A = S₊∙ 46}) P.binary mono
  7 4 refl chart κν² (sym (doubles X 1 κν²) ∙ period) nonzero

module Given (s : fst X) (p : Roots.Half s) where
  open Roots.From s p using (code; decode)

  module At (g : S₊∙ 18 →∙ S₊∙ 3) (e : ∣ g ∣₂ ≡ x) where
    open Rise.At g using (h; module B)
    private
      module V = Value.At (ν 1) (η 6) h
      module D = Select.At (ν 1) (η 6) h (η² 4) up S₈.read
    open Reference.At g e using (reference)

    private
      module With (l : B.LeftNull) where
        q : B.RightNull → fst X
        q v = fst up (B.value (l , v))
        abstract
          tag : (v : B.RightNull) → Σ[ i ∈ Fin 2 ] decode i ≡ q v
          tag v = code (q v) (sym (doubles X 1 (q v)) ∙ Source.For.double g e _ T.∣ (l , v) , refl ∣₁)
          equal : (v w : B.RightNull) → fst (tag v) ≡ fst (tag w) → q v ≡ q w
          equal v w r = sym (snd (tag v)) ∙ cong decode r ∙ snd (tag w)
        module Chosen = D.Given {16} {2} projected
          (Iso.fun ST.PathIdTrunc₀Iso (right g e)) (Odd.finite 3 16)
          reference order l (λ v → fst (tag v)) equal

    abstract
      value : B.Candidate
      value = ST.rec V.set With.Chosen.chosen NineteenSixLeft.component
