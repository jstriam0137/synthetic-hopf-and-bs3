{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyEtaConditional where

-- An oriented stable half selects a short generator on S⁶.
-- Correct the stable value by adding ν₆κ₉ν₂₃ if necessary.

open import Cubical.Foundations.Prelude

private module OrientedPairHalf where
  -- Choose a half of a given involution in a finite 2-primary pair,
  -- then translate it so that it projects to the prescribed half.

  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)

  import Cubical.Data.Sum as Sum
  open import Cubical.Data.Sum.Base using (_⊎_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ChosenCharts using (C; _⊕_)
  open import KernelLabels using (widen)
  import InvolutionRoots as R
  open import ThreeByThree using (Period)
  open IsGroupHom

  module At {G H : Group₀} (c : Comm G) (f : GroupHom G H)
    (z : fst G) (k : Period 2 G z)
    (w s : fst H) (p : fst f z ≡ w)
    (shift : (a : fst H) → pos 2 ℤ[ H ]· a ≡ w →
      (a ≡ s) ⊎ (GroupStr._·_ (snd H) a w ≡ s)) where
    private
      module U = GroupStr (snd G)
      module V = GroupStr (snd H)
      module T₂ = Torsion G c 32
      double = Torsion.scale G c 2
      Binary = T₂.group
      Model = C 32 ⊕ C 4

    Choice = Σ[ v ∈ fst G ] (pos 2 ℤ[ G ]· v ≡ z) × (fst f v ≡ s)

    private
      abstract
        root : GroupEquiv Model Binary → Σ[ v ∈ fst G ] pos 2 ℤ[ G ]· v ≡ z
        root e = fst (fst h) , cong (λ (a : fst Binary) → fst a) (snd h)
          where
          u : fst Binary
          u = z , widen G 1 5 (4 , refl) z k
          h : Σ[ a ∈ fst Binary ] pos 2 ℤ[ Binary ]· a ≡ u
          h = R.transfer {Model} {Binary} e
            (R.pair {C 32} {C 4} (R.cyclic 8 31 refl) (R.cyclic 1 3 refl))
            u (kerGroup≡ T₂.scale k)

        correct : (v : fst G) → pos 2 ℤ[ G ]· v ≡ z → Choice
        correct v t = Sum.rec
          (λ a → v , t , a)
          (λ a → (v U.· z) ,
            (pres· (snd double) v z ∙ cong₂ U._·_ t k ∙ U.·IdR _) ,
            (pres· (snd f) v z ∙ cong (fst f v V.·_) p ∙ a))
          (shift (fst f v) (sym (homPresℤ· f v (pos 2)) ∙ cong (fst f) t ∙ p))

    abstract
      choose : GroupEquiv Model Binary → Choice
      choose e = correct (fst (root e)) (snd (root e))

private module TwentyEtaChosen where
  -- Descend the selected bracket value through representatives of x.
  -- This records the stable double before normalizing the order on S⁶.
  open import Cubical.Foundations.HLevels using (isSetΠ; isSetΣSndProp)
  open import Cubical.Foundations.Pointed using (_→∙_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import KappaNuSquare using (X; κν²)
  open import DyadicPowers using (module Op)
  open import DyadicScale using (doubles)
  open import TwentySixthEntry using (x)
  open import TwentyEtaPrimary using (module Roots)
  open import TwentySixthExact using (A₆)
  open import TwentySixthHalf using (Double)
  import TwentySixthHalf
  import TwentyEtaPrimary
  open ST using (∣_∣₂)

  module Given (s : fst X) (p : Op.twice X s ≡ κν²) where
    private
      at : Roots.Half s
      at = sym (doubles X 1 s) ∙ p
      module A = TwentyEtaPrimary.Given s at

    Candidate = Σ[ v ∈ fst A₆ ] Double v

    private
      abstract
        value : (g : S₊∙ 18 →∙ S₊∙ 3) → ∣ g ∣₂ ≡ x → Candidate
        value g e = let v , t = A.At.value g e in v , TwentySixthHalf.For.double g e v t

    abstract
      chosen : Candidate
      chosen = ST.elim {B = λ z → z ≡ x → Candidate}
        (λ _ → isSetΠ λ _ → isSetΣSndProp ST.squash₂ (λ _ → ST.squash₂ _ _))
        value x refl

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import KappaNuSquare using (X; κν²)
open import DyadicPowers using (module Op)
open import DyadicScale using (doubles)
open import TwentyEtaPrimary using (module Roots)

import TwentyFourthSquare as W
open import TwentySixthRise using (up)
open import TwentySixthExact using (A₆; c₆)
open import TwentyLowerResults using (Marked; normalize; module Six)
open import TwentySixthChart using (Model; Binary)
import TwentySixthDoubles as D

module Given (s : fst X) (p : Op.twice X s ≡ κν²) where
  private
    at : Roots.Half s
    at = sym (doubles X 1 s) ∙ p
    middle = TwentyEtaChosen.Given.chosen s p
    module R = OrientedPairHalf.At c₆ up W.six W.on-six κν² s W.sixth
      (λ a t → Roots.shift a s t at)

    abstract
      marked : Marked
      marked = normalize (fst middle) (snd middle)

      chart : GroupEquiv Model Binary
      chart = Six.With.chart (fst marked) (fst (snd marked))

      choice : R.Choice
      choice = R.choose chart

  generator : fst A₆
  generator = fst choice

  abstract
    double : D.half generator
    double = fst (snd choice)

    stabilizes : fst up generator ≡ s
    stabilizes = snd (snd choice)
