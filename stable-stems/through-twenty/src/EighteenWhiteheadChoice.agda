{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenWhiteheadChoice where

-- Compare the two specified representatives of ν*. A combination of
-- the reversed bracket and the η-product corrects the stable binary
-- coordinates, then the uniquely divisible complement is removed.
-- What remains must lift W₁₉ by its odd James reading.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)

private module DyadicParityLift where
  -- Compare a marked class with representatives of the stable binary
  -- coordinates on which the parity vanishes.  The remaining stable
  -- component lifts along multiplication by 2ʳ and has parity zero.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Sigma using (_×_; ≡-×)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import StemSeven.TorsionTransfer using (Comm)
  open import DyadicPowers using (size)
  import SplitPrimaryLifts
  open IsGroupHom

  module Along {A U B L R : Group₀} (r : ℕ) (c : Comm A)
      (p : GroupHom A B) (onto : isSurjective p)
      (bound : (x : fst A) → isInKer p x → pos (size r) ℤ[ A ]· x ≡ GroupStr.1g (snd A))
      (e : GroupEquiv (DirProd U L) B) (d : GroupEquiv L L)
      (twice : (x : fst L) → fst (fst d) x ≡ GroupStr._·_ (snd L) x x)
      (s : GroupHom U A)
      (hit : (x : fst U) → fst p (fst s x) ≡ fst (fst e) (x , GroupStr.1g (snd L)))
      (q : GroupHom A R)
      (two : (x : fst R) → GroupStr._·_ (snd R) x x ≡ GroupStr.1g (snd R)) where
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module V = GroupStr (snd U)
    module T = GroupStr (snd R)
    private
      module D = SplitPrimaryLifts.Dyadic r c p onto idGroupEquiv bound e d twice s hit
        using (complement; liftComplement)
      right = D.liftComplement
      back = invEq (fst e)
      odd = compGroupHom right q
      abstract
        vanishes : (l : fst L) → isInKer odd l
        vanishes l = cong (fst odd) (sym (secEq (fst d) l) ∙ twice v)
          ∙ pres· (snd odd) v v ∙ two _
          where
          v : fst L
          v = invEq (fst d) l

    Output : fst A → Type
    Output x = Σ[ a ∈ fst A ] isInKer p a × (fst q a ≡ fst q x)

    abstract
      remove : (x : fst A) → fst (back (fst p x)) ≡ V.1g → Output x
      remove x z = x X.· X.inv (fst right l) ,
        (pres· (snd p) x _ ∙ cong (fst p x Y.·_) (presinv (snd p) _
          ∙ cong Y.inv (D.complement l ∙ cong (fst (fst e)) (≡-× (sym z) refl)
              ∙ secEq (fst e) (fst p x))) ∙ Y.·InvR _) ,
        (pres· (snd q) x _ ∙ cong (fst q x T.·_) (presinv (snd q) _
          ∙ cong T.inv (vanishes l) ∙ GroupTheory.inv1g R) ∙ T.·IdR _)
        where
        l : fst L
        l = snd (back (fst p x))

      formula : (x : fst A) (z : fst (back (fst p x)) ≡ V.1g) →
        x X.· X.inv (fst right (snd (back (fst p x)))) ≡ fst (remove x z)
      formula x z = refl

    module Compare (f : GroupHom A U) (read : (x : fst A) → fst f x ≡ fst (back (fst p x)))
        (x y z : fst A) (ay : isInKer q y) (az : isInKer q z)
        (i j : ℕ)
        (relation : (pos i ℤ[ U ]· fst f y) V.· (pos j ℤ[ U ]· fst f z) ≡ fst f x) where
      private
        y' = pos i ℤ[ A ]· y
        z' = pos j ℤ[ A ]· z
        b = y' X.· z'
        a = x X.· X.inv b
        abstract
          projects : fst f b ≡ fst f x
          projects = pres· (snd f) y' z'
            ∙ cong₂ V._·_ (homPresℤ· f y (pos i)) (homPresℤ· f z (pos j)) ∙ relation

          even : isInKer q b
          even = pres· (snd q) y' z'
            ∙ cong₂ T._·_ (homPresℤ· q y (pos i) ∙ cong (pos i ℤ[ R ]·_) ay ∙ rUnitℤ· R (pos i))
              (homPresℤ· q z (pos j) ∙ cong (pos j ℤ[ R ]·_) az ∙ rUnitℤ· R (pos j)) ∙ T.·IdR _

          trivial : fst (back (fst p a)) ≡ V.1g
          trivial = sym (read a) ∙ pres· (snd f) x _
            ∙ cong (fst f x V.·_) (presinv (snd f) b ∙ cong V.inv projects) ∙ V.·InvR _

          parity : fst q a ≡ fst q x
          parity = pres· (snd q) x _ ∙ cong (fst q x T.·_) (presinv (snd q) b
            ∙ cong T.inv even ∙ GroupTheory.inv1g R) ∙ T.·IdR _

      corrected : Output x
      corrected = let u , m , n = remove a trivial in u , m , n ∙ parity

      -- A desuspension of each input and of the odd correction
      -- gives a desuspension of the resulting relative class.
      module Lower {G : Group₀} (E : GroupHom G A) where
        private module W = GroupStr (snd G)

        abstract
          descend : (u v w : fst G) → fst E u ≡ x → fst E v ≡ y → fst E w ≡ z →
            ((t : GroupHom L A) (l : fst L) → Σ[ d ∈ fst G ] fst E d ≡ fst t l) →
            Σ[ d ∈ fst G ] fst E d ≡ fst corrected
          descend u v w m n o section = h W.· W.inv leaf ,
            pres· (snd E) h _ ∙ cong₂ X._·_ lift-h (presinv (snd E) leaf ∙ cong X.inv eq)
              ∙ formula a trivial
            where
            v' w' c' h leaf : fst G
            v' = pos i ℤ[ G ]· v
            w' = pos j ℤ[ G ]· w
            c' = v' W.· w'
            h = u W.· W.inv c'
            leaf = fst (section right (snd (back (fst p a))))
            eq : fst E leaf ≡ fst right (snd (back (fst p a)))
            eq = snd (section right (snd (back (fst p a))))

            lift-c : fst E c' ≡ b
            lift-c = pres· (snd E) v' w' ∙ cong₂ X._·_
              (homPresℤ· E v (pos i) ∙ cong (pos i ℤ[ A ]·_) n)
              (homPresℤ· E w (pos j) ∙ cong (pos j ℤ[ A ]·_) o)

            lift-h : fst E h ≡ a
            lift-h = pres· (snd E) u _ ∙ cong₂ X._·_ m (presinv (snd E) c' ∙ cong X.inv lift-c)

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×; _×_)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import HigherBinary using (module Stem18)
open import EighteenUpperColumns
open import EighteenSuspensionKernels using (stabilize₁₇; module At₁₇)
open import NuStarPrimary using (A; module P)
open import NuStarSuspension using (late)
open import NuStarUnstableDetection using (project; c)
open import EighteenSixteenSection using (module Ingredients)
import EighteenBinary as B
import EighteenEtaReading as Eta
import EighteenUpper
import EighteenRimDouble as Rim
import EighteenUpperParity as Q
import EighteenUpperCharts
import NuStarEvenLift as Even
import NuStarChosenSixteen as Odd
import NuStarUnstableDetection as D

import CyclicDyadicPair
open IsGroupHom

private
  module X = GroupStr (snd A₁₇)
  module H = GroupStr (snd Rim.J.Z)
  module Y = GroupStr (snd Stem18.L)
  module L = Q.L

  x = fst E₁₆ Odd.generator
  y = Even.selected
  z = fst E₁₆ Ingredients.y
  q = Even.parity

  abstract
    onto₁₇ : isSurjective D.rise
    onto₁₇ = compSurjective stabilize₁₇ (GroupEquiv→GroupHom (Stem.stabilize 18 26))
      (compSurjective from-seventeen E₁₉ upper Nineteen.suspension-onto)
      (λ a → T.∣ invEq late a , secEq late a ∣₁)

    back : (v : fst A₁₇) → isInKer D.rise v → isInKer stabilize₁₇ v
    back v e = sym (retEq late (fst stabilize₁₇ v))
      ∙ cong (invEq late) (e ∙ sym (pres1 (snd (Stem.stabilize 18 26)))) ∙ retEq late _

    bound : (v : fst A₁₇) → isInKer D.rise v → Period 8 A₁₇ v
    bound v e = T.rec (X.is-set _ _) (λ { (t , p) →
      cong fst (Chart.period 7 (kerGroup stabilize₁₇) (At₁₇.chart t p) (v , back v e)) }) (upper w)

    twice : (v : fst Stem18.L) → fst (fst Stem18.twice) v ≡ (v Y.· v)
    twice v = Σ≡Prop (λ _ → T.squash₁) refl

    two : (v : fst L.L.group) → (v L.V.· v) ≡ L.V.1g
    two v = kerGroup≡ L.L.scale (cong (fst v H.·_) (sym (H.·IdR _)) ∙ snd v)

    hit : (a : fst A) → fst D.rise (fst (fst Odd.upper) a) ≡ fst P.put a
    hit a = cong (fst late) (snd Odd.upper a)

    live : fst q x ≡ L.marked
    live = Q.Parity.triangle Odd.generator ∙ Sum.rec (λ p → Empty.rec (Odd.odd p)) (λ r → r)
      (L.cases (fst Q.h Odd.generator))

    short : isInKer q z
    short = Q.Parity.triangle Ingredients.y ∙ kerGroup≡ L.L.scale
      (multiply Rim.J.Z t 6 2 ∙ cong (pos 6 ℤ[ Rim.J.Z ]·_)
        (send {n = 2} Rim.H₁₆ Ingredients.y (Ingredients.eta-two Ingredients.source)) ∙ rUnitℤ· Rim.J.Z (pos 6))
      where
      t : fst Rim.J.Z
      t = fst Rim.H₁₆ Ingredients.y

  module Marked = B.Model.With A B.comm (fst project y) (fst project z)
    (subst (CyclicDyadicPair.Independent A 2 0 (fst project y)) (sym Ingredients.q) Even.pair) using (chart)
  e = Marked.chart EighteenUpper.binary
  coordinates = invEq (fst e) (fst project x)
  module Correct = DyadicParityLift.Along 3 c D.rise onto₁₇ bound P.chart Stem18.twice twice
    (fst Odd.upper) hit q two using (module Compare)
  module Witness = Correct.Compare project (λ _ → refl) x y z Even.even short
    (fst (fst coordinates)) (fst (snd coordinates)) (secEq (fst e) (fst project x))
    using (module Lower; corrected)

generator : fst A₁₇
generator = fst Witness.corrected

abstract
  suspends : fst from-seventeen generator ≡ w
  suspends = sym (retEq (fst Q.Split.equiv) (fst from-seventeen generator))
    ∙ cong (invEq (fst Q.Split.equiv)) (≡-× (snd (snd Witness.corrected) ∙ live ∙ sym Q.Parity.value)
        (back generator (fst (snd Witness.corrected)) ∙ sym Nineteen.square-suspends-to-zero))
    ∙ retEq (fst Q.Split.equiv) w

module Charts = EighteenUpperCharts.With generator suspends Odd.upper
  using (generator₁₇; generator₁₈; on₁₇; on₁₈; stable₁₇; stable₁₈; suspension)
open Charts public using (on₁₇; on₁₈; generator₁₇; generator₁₈; suspension; stable₁₇; stable₁₈)

-- Each ingredient, except the purely odd correction, is the
-- suspension of a specified class. For the odd term we use that
-- every double admits a lift with zero James invariant.
private module Lower = Witness.Lower E₁₆ using (descend)

abstract
  descend : ((t : GroupHom Stem18.L A₁₇) (l : fst Stem18.L) →
    Σ[ v ∈ fst A₁₆ ] fst E₁₆ v ≡ fst t l) →
    Σ[ v ∈ fst A₁₆ ] fst E₁₆ v ≡ generator
  descend = Lower.descend Odd.generator Even.precursor Ingredients.y refl refl refl

  doubled : (v : fst A₁₇) →
    T.∥ Σ[ u ∈ fst A₁₆ ] (fst E₁₆ u ≡ (v X.· v)) × isInKer Rim.H₁₆ u ∥₁
  doubled v = T.rec T.squash₁ (λ { (x , e) →
    T.map (λ { (y , t) → fst Rim.E₁₅ y , t ∙ e , Rim.J.suspends y })
      (Q.even x (sym (Q.Parity.triangle x) ∙ cong (fst q) e
        ∙ pres· (snd q) v v ∙ two _)) }) (sixteen (v X.· v))
