{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenBinary where

-- The two-primary classification and both of its marked elements.
-- The possible ternary summand is kept explicit throughout.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import StemDescent using (Stable; from-five; Bottom; module AtTwo)
open import Cubical.Relation.Nullary using (¬_)
import KappaNonzero
open import KappaConstruction using (Kappa)
open import EighthClassification using (Klein)
open import FourteenNuDeath public using (vanishes; exponent)
import StemSeven.CoprimeSplit as CRT
import FourteenResidueImages as Residue
import MarkedSigmaSquare as Square
import TernaryReversal
import SpectrumCharts as Spectrum
import SectionMarkings as Marks
import FourteenSpectrumMarks as Marked
import FifteenEta as Eta
open IsGroupHom

private
  module Two = Torsion Stable (π'-comm 28 {A = S₊∙ 16}) 2
  module Three = Torsion Stable (π'-comm 28 {A = S₊∙ 16}) 3
module Binary = AtTwo vanishes
private
  module A = GroupStr (snd Stable)
  module Split = CRT.On Stable (π'-comm 28 {A = S₊∙ 16})
  module Decompose = Split.Split 2 3 (inverse 2 3 1 1 refl)

chart : GroupEquiv Klein Two.group
chart = Binary.chart

σ² κ : fst Stable
σ² = Square.value
κ = fst (fst (fst chart) ((0 , tt) , (1 , tt)))

-- Retain the entire three-torsion group as the second factor.
Coordinates = DirProd Klein Three.group

decomposition : GroupEquiv Coordinates Stable
decomposition = compGroupEquiv (CRT.product chart idGroupEquiv)
  (compGroupEquiv Decompose.equivalence (Split.full 6 exponent))

abstract
  at-square : fst (fst (fst chart) ((1 , tt) , (0 , tt))) ≡ σ²
  at-square = Binary.square

  bracket : Kappa κ
  bracket = Binary.bracket

  twice : Period 2 Stable κ
  twice = snd (fst (fst chart) ((0 , tt) , (1 , tt)))

  nonzero : ¬ (κ ≡ 1π' 30)
  nonzero p = KappaNonzero.excludes-zero (subst Kappa p bracket)

  binary-projection : (x : fst Stable) → Period 2 Stable (fst Three.scale x)
  binary-projection x = sym (multiply Stable x 2 3) ∙ exponent x

private
  module R = Residue.For Three.scale binary-projection
  module F = R.Kills (cong (fst Three.scale) vanishes ∙ pres1 (snd Three.scale))

  abstract
    fix : (x : fst Stable) → Period 2 Stable x → fst Three.scale x ≡ x
    fix x p = cong (x A.·_) p ∙ A.·IdR x

abstract
  -- Triple any member of the fourfold bracket to get the same κ.
  normalize : (x : fst Stable) → Kappa x → pos 3 ℤ[ Stable ]· x ≡ κ
  normalize x t = R.on-kappa x t ∙ sym (R.on-kappa κ bracket) ∙ fix κ twice

  unique : (x : fst Stable) → Kappa x → Period 2 Stable x → x ≡ κ
  unique x t h = sym (fix x h) ∙ normalize x t

  characterized : isContr (Σ[ x ∈ fst Stable ] Kappa x × Period 2 Stable x)
  characterized = (κ , bracket , twice) , λ z → Σ≡Prop
    (λ _ → Cubical.Foundations.HLevels.isProp× T.squash₁ (A.is-set _ _))
    (sym (unique (fst z) (fst (snd z)) (snd (snd z))))

  from-five-period : (v : Bottom) → Period 3 Stable (fst from-five v)
  from-five-period = F.five

  image : (x : fst Stable) → isInIm from-five x ≡ Period 3 Stable x
  image x = hPropExt T.squash₁ (A.is-set _ _)
    (T.rec (A.is-set _ _) (λ t → cong (pos 3 ℤ[ Stable ]·_) (sym (snd t)) ∙ from-five-period (fst t)))
    (λ p → subst (isInIm from-five)
      (sym (multiply Stable x 2 2) ∙ cong (x A.·_) p ∙ A.·IdR _)
      (TernaryReversal.doubles (pos 2 ℤ[ Stable ]· x)))

  eta : fst Eta.product κ ≡ Eta.ηκ
  eta = Eta.on-kappa κ bracket

square-code kappa-code : fst Coordinates
square-code = ((1 , tt) , (0 , tt)) , GroupStr.1g (snd Three.group)
kappa-code = ((0 , tt) , (1 , tt)) , GroupStr.1g (snd Three.group)

module Along {V : Group₀} (e : GroupEquiv Stable V) where
  private module W = GroupStr (snd V)
  chart-at : GroupEquiv Coordinates V
  chart-at = compGroupEquiv decomposition e
  square-at = fst (fst e) σ²
  kappa-at = fst (fst e) κ

  abstract
    square : fst (fst chart-at) square-code ≡ square-at
    square = cong (fst (fst e)) (A.·IdR _ ∙ at-square)

    kappa : fst (fst chart-at) kappa-code ≡ kappa-at
    kappa = cong (fst (fst e)) (A.·IdR κ)

    period : (x : fst V) → Period 6 V x
    period x = subst (Period 6 V) (secEq (fst e) x)
      (send {n = 6} (GroupEquiv→GroupHom e) _ (exponent (invEq (fst e) x)))

    order : Period 2 V kappa-at
    order = send {n = 2} (GroupEquiv→GroupHom e) κ twice

module StableSphere (k : ℕ) = Along (Stem.stabilize 14 k)

module Section (k : ℕ) where
  open Along (Spectrum.from-base 14 k) public
  module S = Marks.At 14 k
  abstract
    marked : Marked.At.Bracket k kappa-at
    marked = subst Kappa (sym (S.base κ)) bracket

    unique-at : (x : fst (Spectrum.G 14 k)) → Marked.At.Bracket k x →
      Period 2 (Spectrum.G 14 k) x → x ≡ kappa-at
    unique-at x b p = sym (S.section x) ∙ cong S.up
      (unique (S.down x) b (send {n = 2} S.to-base x p))
