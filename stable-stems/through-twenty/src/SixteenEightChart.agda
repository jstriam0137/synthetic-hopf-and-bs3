{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenEightChart where

-- The octonionic splitting contributes the ninth stable stem.

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import ChosenCharts using (C; _⊕_)

private module SixteenSevenChart where
  -- With injectivity at S⁵ the two lower axes survive and the
  -- remaining axes are Eζ′ and σ′μ₁₄. Both disappear at S⁹.

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
  open import SixteenSixExact using (A₅; H; E₅)
  open import SixteenSixDouble using (E₆)
  open import SixteenSixExponent using (Previous; A₇; Up; c)
  open import SevenRestriction using (encode; u; letter; one)
  open import ThreeByThree using (Period)
  open import SixteenSevenAxis using (module Cup)
  open import SevenEvenComposite using (E²)
  import SixteenSixExact as Low
  import SixteenSixKernel as K
  import SixteenSixHalf as Half
  import SixteenSevenExact as High
  import SixteenSevenAxis as Axis
  import SixJames
  import SevenFibreHopf as J
  import ElevenComplete
  import TenthComplete as Ten
  import BinaryCancellationFactor
  import CyclicOrder504
  import BinarySuspensionImage

  private module SixthFamilyCompletion where
    -- With injectivity at S⁵ the two lower axes survive and the
    -- remaining axes are Eζ′ and σ′μ₁₄. Both disappear at S⁹.
    import SixthSuspendedFamily as L
    import ProjectedBinaryPair
    open IsGroupHom

    P = C 2 ⊕ C 2 ⊕ A₅
    Chart = GroupEquiv P A₇
    Marks : Chart → Type₀
    Marks e = isInKer E² (fst (fst e) ((1 , tt) , (0 , tt) , 1π' 21))
      × isInKer E² (fst (fst e) ((0 , tt) , (1 , tt) , 1π' 21))
      × ((a : fst A₅) → fst (fst e) ((0 , tt) , (0 , tt) , a) ≡ fst Up a)

    private
      module At (b : (x : fst A₇) → Period 2 A₇ x) (h : Cup.James) (p : Cup.Agreement encode u h) where
        module V = High.At h p
        module U = ProjectedBinaryPair.At (π'-comm 21 {A = S₊∙ 7}) b (J.H h 21)
          (Ten.stable 1) E² E₆ Up V.killed (λ x → V.exact x (b x))
        abstract
          obtain : T.∥ Σ[ f ∈ L.Family ] L.Data f ∥₁ → T.∥ Σ[ e ∈ Chart ] Marks e ∥₁
          obtain d = U.obtain d (Axis.At.witness h p)

    abstract
      obtain : ((x : fst A₇) → Period 2 A₇ x) → T.∥ Σ[ f ∈ L.Family ] L.Data f ∥₁ →
        T.∥ Σ[ e ∈ Chart ] Marks e ∥₁
      obtain b d = T.rec T.squash₁ (λ a → At.obtain b (fst a) (snd a) d) (Cup.extension encode one u letter)

  import SixteenSixImage as Im
  import ProjectedBinarySplit
  open IsGroupHom

  import SixthSuspendedFamily as L
  module M = SixthFamilyCompletion
  open M public using (P; Chart; Marks)

  module At (exp : Previous) where
    abstract
      chart : isInjective E₅ → ((x : fst A₇) → Period 2 A₇ x) → T.∥ Σ[ e ∈ Chart ] Marks e ∥₁
      chart mono bound = M.obtain bound (T.rec T.squash₁
        (λ a → T.rec T.squash₁
          (λ x → L.At.On.obtain exp (fst a) (snd a) mono bound (fst x) (fst (snd x)) (snd (snd x)))
          (Im.At.section exp (fst a) (snd a))) SixJames.extension)

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import SixteenSixExact using (A₅; E₅)
open import SixteenSixExponent using (A₇; Previous)
open import ThreeByThree using (Period)
import OctonionicSplitting as Oct
import NineClassification

A₈ = π'Gr 23 (S₊∙ 8)
K = C 2 ⊕ C 2
P = C 2 ⊕ K
Q = C 2 ⊕ C 2 ⊕ K

module At (exp : Previous) (mono : isInjective E₅) (upper : (x : fst A₇) → Period 2 A₇ x)
  (lower : T.∥ GroupEquiv K A₅ ∥₁) where

  abstract
    twenty-three-seven : T.∥ GroupEquiv Q A₇ ∥₁
    twenty-three-seven = T.map2 (λ a b → compGroupEquiv
      (GroupEquivDirProd idGroupEquiv (GroupEquivDirProd idGroupEquiv a)) (fst b))
      lower (SixteenSevenChart.At.chart exp mono upper)

    twenty-four-eight : T.∥ GroupEquiv (P ⊕ Q) A₈ ∥₁
    twenty-four-eight = T.map2 (λ e u → compGroupEquiv (GroupEquivDirProd e u) (Oct.splitting 22))
      (NineClassification.classified 4) twenty-three-seven
