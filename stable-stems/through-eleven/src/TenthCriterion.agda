{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthCriterion where

-- A conditional classification. No bound or detection hypothesis is
-- assumed outside the modules that explicitly take it as an argument.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.TorsionTransfer using (Comm)
open import StableStems.Range using (module Stem)
open import SmallTorsion using (nine-to-three; twenty-four-to-twelve)
open import CyclicTests using (module Six)
import TodaCoset
import BetaOne as B
import MuProduct as M
import MuClassification as Moore
import NineClassification as Nine
import MooreToda
import SpectrumCharts as Spectrum

-- For any spherical Toda bracket, if x and 2x are members, so is 3x.
-- Translate twice by the same pair of indeterminacy classes.
module Progression {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
  (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  open TodaCoset.For f g h
  open TodaCoset.For.B.K f g h using (Member)
  private module A = GroupStr (snd G)

  abstract
    third : (x : fst G) → Member x → Member (x A.· x) → Member (pos 3 ℤ[ G ]· x)
    third x p q = T.rec T.squash₁ step (difference (x , p) (x A.· x , q))
      where
      step : (Σ[ a ∈ fst L ] Σ[ b ∈ fst R ] sum x a b ≡ x A.· x) → Member (pos 3 ℤ[ G ]· x)
      step (a , b , e) = subst Member path (translate (x A.· x , q) a b)
        where
        u : fst G
        u = fst pre a
        v : fst G
        v = fst post b
        path : sum (x A.· x) a b ≡ pos 3 ℤ[ G ]· x
        path = cong (u A.·_) (sym (A.·Assoc x x v))
          ∙ A.·Assoc u x (x A.· v) ∙ cong (A._· (x A.· v)) (π'-comm m {A = D} u x)
          ∙ sym (A.·Assoc x u (x A.· v))
          ∙ cong (x A.·_) (e ∙ cong (x A.·_) (sym (A.·IdR x)))

G = M.Ten
private
  module A = GroupStr (snd G)
  comm : Comm G
  comm = π'-comm 20 {A = S₊∙ 12}

Upper = Bound 6 (fst G)
DetectBeta = ¬ B.Bracket.Member A.1g

module Bounded (small : Upper) where
  abstract
    twelve : pos 12 ℤ[ G ]· M.σ·ν ≡ A.1g
    twelve = twenty-four-to-twelve G small M.σ·ν M.sigma-nu-period

    three : (c : B.Candidate) → pos 3 ℤ[ G ]· fst c ≡ A.1g
    three c = nine-to-three G small (fst c) (B.nine (fst c) (snd c))

    triple-zero : B.triple ≡ A.1g
    triple-zero = T.rec (A.is-set _ _) (λ c → B.computes c ∙ three c) B.exists

  module Mark = M.IfTwelve twelve
  μη : fst G
  μη = Mark.value

  abstract
    two : pos 2 ℤ[ G ]· μη ≡ A.1g
    two = T.rec (A.is-set _ _) (λ c →
      cong (pos 2 ℤ[ G ]·_) (Mark.computes c) ∙ M.twice (Nine.μ c)) Moore.exists

    via-eleven : ¬ (M.μη² ≡ 1π' 24) → ¬ (μη ≡ A.1g)
    via-eleven nz p = T.rec isProp⊥ (λ c →
      M.detection nz (Nine.μ c) (MooreToda.contains c) (sym (Mark.computes c) ∙ p)) Moore.exists

  -- A single nonzero member suffices for a chart relative to that member.
  module WithMember (nx : ¬ (μη ≡ A.1g)) (c : B.Candidate) (ny : ¬ (fst c ≡ A.1g)) where
    module Pair = Six G comm μη (fst c) two (three c)
    module D = Pair.Detected nx ny
    chart : GroupEquiv (ℤGroup/ 6) G
    chart = D.chart small

  -- To avoid a choice of member it suffices to exclude zero from the
  -- bracket. Its only possible second nonzero value is the double, which
  -- would force the triple (zero) to belong to the same bracket.
  module Detected (nx : ¬ (μη ≡ A.1g)) (avoid : DetectBeta) where
    private
      module P = Progression B.left B.middle B.right

      abstract
        nz : (c : B.Candidate) → ¬ (fst c ≡ A.1g)
        nz c e = avoid (subst B.Bracket.Member e (snd c))

        unique : isProp B.Candidate
        unique c d = Σ≡Prop (λ _ → T.squash₁)
          (WithMember.D.unique nx c (nz c) small (fst d) (three d) (nz d) λ eq →
            avoid (subst B.Bracket.Member (three c)
              (P.third (fst c) (snd c) (subst B.Bracket.Member eq (snd d)))))

    β₁ : B.Candidate
    β₁ = T.rec unique (λ c → c) B.exists

    singleton : isContr B.Candidate
    singleton = β₁ , unique β₁

    -- The detector and the bound also force both mixed Hopf products
    -- giving the indeterminacy to vanish.
    abstract
      products : (B.σ·α₁ ≡ A.1g) × (B.α₁·σ ≡ A.1g)
      products = transport B.singleton-criterion unique

    private module W = WithMember nx β₁ (nz β₁)
    open W public using (chart)

    abstract
      at-one : fst (fst chart) (1 , tt) ≡ μη A.· fst β₁
      at-one = W.Pair.at-one

      at-three : fst (fst chart) (3 , tt) ≡ μη
      at-three = W.Pair.at-three

      at-four : fst (fst chart) (4 , tt) ≡ fst β₁
      at-four = W.Pair.at-four

    stable : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Stem.G 10 k)
    stable k = compGroupEquiv chart (Stem.stabilize 10 k)

    spectrum : (k : ℕ) → GroupEquiv (ℤGroup/ 6) (Spectrum.G 10 k)
    spectrum k = compGroupEquiv chart (Spectrum.from-base 10 k)
