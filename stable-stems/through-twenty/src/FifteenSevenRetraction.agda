{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSevenRetraction where

open import StableStems.Range using (module Stem)
open import SevenFibreHopf using (H)

private module FifteenSevenBoundary where
  -- H₇ reads the Whitehead kernel left after the octonion splitting.
  -- On the stable eighth stem this map is multiplication by η.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Pointed using (_∘∙_)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import StableStems.ClassicalLow using (first)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemSeven.Projection using (D₇)
  open import UnstableClient using (fourteen-seven)
  open import BS3OctonionicProjection using (projection; spherical)
  open import LowProducts using (η)
  open import SevenLiftClass using (σ′)
  open import SevenRestriction using (encode; u)
  open import SuspensionComposition using (module Post)
  open import FifteenOctonionCoordinates using (D; read)
  import StemSeven.NormalForm as Form
  import StemSeven.Client as Seven
  import OctonionicSquare as O
  import JamesCupLift
  import LoopHopf
  import SevenLift
  import SevenColumns
  import SixthFibre
  import NineSpectrumEta
  open S using (∣_∣₂)

  module Cup = JamesCupLift.At 4 using (Agreement; James)
  module On (h : Cup.James) (p : Cup.Agreement encode u h) where
    private
      module N = Form.On projection spherical using (half-to-square)
      module X = Chart 119 D₇ fourteen-seven using (generates)
      module Y = Chart 1 (Stem.G 1 10) (first 10) using (period)
      module M = O.OddImage (π'-comm 12 {A = S₊∙ 7}) σ′ (H h 12) (Y.period (fst (H h 12) σ′))
        using (read)
      module J = LoopHopf.Between (S₊∙ 6) (S₊∙ 12) using (module Right)
      raise = compGroupEquiv (Stem.step 8 3) (Stem.step 8 4)
      abstract
        delta : fst (H h 12) O.δ ≡ ∣ η 10 ∣₂
        delta = M.read O.δ (fst (invEq (fst fourteen-seven) O.δ)) (X.generates O.δ)
          (λ a → Seven.On.no-half projection spherical (N.half-to-square a))
          ∙ SevenLift.On.lower-value h (fst p) (SevenColumns.On.embedding h (SixthFibre.On.pulls h p))

        lower : (x : fst (Stem.G 8 3)) →
          fst (H h 20) (fst D (fst (fst raise) x)) ≡
            fst (π'∘∙Hom 21 (η 10)) (fst (fst (Stem.step 8 3)) x)
        lower = S.elim (λ _ → S.isSetPathImplicit) λ g →
          cong (fst (H h 20)) (read (suspMap 20 g)) ∙ J.Right.natural 20 12 g h O.δ
            ∙ cong (S.map (_∘∙ suspMap 20 g)) delta

    abstract
      stable : (x : fst (Stem.G 8 0)) → fst (H h 20) (fst D (fst (fst (Stem.stabilize 8 5)) x)) ≡
        fst (fst (Stem.stabilize 9 2)) (NineSpectrumEta.right-η x)
      stable x = lower (fst (fst (Stem.stabilize 8 3)) x)
        ∙ sym (Post.natural 19 11 10 (η 8) 2 (fst (fst (Stem.stabilize 8 2)) x))
        ∙ cong (fst (fst (Stem.stabilize 9 2))) (NineSpectrumEta.commute x)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SevenRestriction using (encode; u; letter; one)
import SelectedJamesPairs
open import FifteenOctonionCoordinates using (D)
open import FifteenSevenLower using (A; B₇)
open FifteenSevenBoundary using (module On; module Cup)
import NineProducts
import ChosenEtaRetraction as R

Section = Σ[ r ∈ GroupHom B₇ A ] ((x : fst A) → fst r (fst D x) ≡ x)

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  private
    e = Stem.stabilize 8 5
    k = Stem.stabilize 9 2
    f = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv k))
      (compGroupHom R.retract (GroupEquiv→GroupHom e))
    r = compGroupHom (H h 20) f

    abstract
      value : (x : fst (Stem.G 8 0)) → fst r (fst D (fst (fst e) x)) ≡ fst (fst e) x
      value x = cong (fst f) (On.stable h p x) ∙ cong (fst (fst e))
        (cong (fst R.retract) (retEq (fst k) (fst NineProducts.by-η x)) ∙ R.section x)

  marked : Section
  marked = r , λ x → cong (fst (compGroupHom D r)) (sym (secEq (fst e) x))
    ∙ value (invEq (fst e) x) ∙ secEq (fst e) x

private
  module James = SelectedJamesPairs.At.With 4 encode one u letter using (module Value)
  module Chosen = James.Value isSetGroupHom (λ h p → fst (At.marked h p)) using (possible; value)

-- Only the map into homotopy classes is needed. The connected
-- space of ordered-pair representatives selects this map uniquely.
selected : Section
fst selected = Chosen.value
snd selected x = T.rec (Cubical.Algebra.Group.Base.GroupStr.is-set (snd A) _ _)
  (λ { (h , p , q) → cong (λ f → fst f (fst D x)) q ∙ snd (At.marked h p) x })
  Chosen.possible

section : T.∥ Section ∥₁
section = T.∣ selected ∣₁
