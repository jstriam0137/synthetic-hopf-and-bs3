{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenMiddle where

-- The two middle groups are determined by the integral EHP sequence.
-- The cyclic factor on S¹⁰ is [ι₁₀,ι₁₀]σ₁₉. The other factor
-- suspends from the chosen first coordinate on S⁹.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module BinaryCyclicCharts where
  -- A four-dimensional elementary group X and a cyclic-by-binary G.
  -- A chosen first vector of X projects to the unique generator of Z.
  -- Its suspension splits G, so the two charts agree on this vector.
  open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
  open import Cubical.Data.Fin.Properties using (pigeonhole)
  open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
  import Cubical.Data.Sum.Base as Sum
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (Comm)
  open import StemThree.FiniteFamilyBound using (ImageBound; Bound)
  open import StemThree.BoundExhaustion using (finite-equivalence)
  open import FiniteKernelLift using (Family)
  open import ThreeByThree using (send; Period)
  open import SevenSplit using (C₂; module Extend)
  import FiniteBinaryAxes as Axes
  import BinaryCyclicPassage as Pass
  open IsGroupHom

  Four = DirProd (DirProd (DirProd C₂ C₂) C₂) C₂
  base : fst Four
  base = ((fone , fzero) , fzero) , fzero

  module At {X G C Z : Group₀} (commX : Comm X) (commG : Comm G)
    (f : GroupHom X G) (q : GroupHom G Z) (i : GroupHom C G)
    (n m : ℕ) (size : 2 · m ≡ suc n)
    (e : GroupEquiv (ℤGroup/ suc n) C) (z : GroupEquiv C₂ Z)
    (lift : (v : fst G) → isInKer q v → isInIm i v)
    (kill : (a : fst C) → isInKer q (fst i a))
    (exp : (x : fst X) → Period 2 X x)
    (family : Family 16 (fst X))
    (upper : (k : ℕ) → ImageBound k (fst f) → Bound (k · 4) (fst X)) where
    module S = Pass.Step f q i n e z lift exp using (module Detect; module Last; bound; live; r)
    private
      module A = GroupStr (snd X)
      module V = GroupStr (snd G)

    abstract
      bound : Bound 16 (fst X)
      bound = upper 4 S.bound

      big : ¬ ImageBound 2 (fst f)
      big small = T.rec Empty.isProp⊥ (λ { (v , t) →
        let j , k , diff , p = pigeonhole {m = 8} {n = 16} (7 , refl) v
        in diff (snd family {j} {k} (t j k p)) }) (upper 2 small 16 (fst family))

    all : Fin 16 ≃ fst X
    all = fst family , finite-equivalence A.is-set bound (fst family) (snd family)
    module First = Axes.Pivot S.r z exp 16 all (S.live big)
      using (at-one; axis; injective; nonzero; onto; point; value)
    private
      module Add (K : Group₀) = Axes.Add {K = K} commX exp 16 all
      module B = Add C₂ 2 (idEquiv _) (13 , refl) First.axis First.injective
        using (first; hom; indices; injective)
      module D = Add (DirProd C₂ C₂) 4 B.indices (11 , refl) B.hom B.injective
        using (first; hom; indices; injective)
      module F = Add (DirProd (DirProd C₂ C₂) C₂) 8 D.indices (7 , refl) D.hom D.injective
        using (first; hom; indices; injective)

    left : GroupEquiv Four X
    left = Axes.Full.chart 16 F.indices bound F.hom F.injective

    abstract
      first : fst (fst left) base ≡ First.point
      first = F.first ((fone , fzero) , fzero) ∙ D.first (fone , fzero) ∙ B.first fone ∙ First.at-one

      stable : fst S.r (fst (fst left) base) ≡ S.Last.generator
      stable = cong (fst S.r) first ∙ First.value

    abstract
      monic : (h : GroupHom G C) → ((x : fst X) → isInKer h (fst f x)) →
        ((a : fst C) → isInIm h (pos 2 ℤ[ C ]· a)) → isInjective i
      monic h zero doubles = S.Detect.Even.monic h zero doubles First.onto m size big

    module Right (inj : isInjective i) where
      u = fst f First.point
      private
        module J = Extend C G i commG u (send {n = 2} f First.point (exp First.point))
          using (module Detect; first; hom; last)
        read : (v : fst G) → isInKer q v ⊎ (fst q v ≡ fst q u)
        read v = Sum.map (λ p → p) (λ p → p ∙ sym First.value) (S.Last.cases (fst q v))
        module Detect = J.Detect inj Z q kill lift First.nonzero read

      right : GroupEquiv (DirProd (ℤGroup/ suc n) C₂) G
      right = compGroupEquiv (GroupEquivDirProd e idGroupEquiv)
        ((fst J.hom , Detect.complete) , snd J.hom)

      abstract
        cyclic : (k : Fin (suc n)) → fst (fst right) (k , fzero) ≡ fst i (fst (fst e) k)
        cyclic k = J.first _

        suspension : fst (fst right) (fzero , fone) ≡ fst f (fst (fst left) base)
        suspension = cong (λ x → fst J.hom (x , fone)) (pres1 (snd e)) ∙ J.last
          ∙ cong (fst f) (sym first)

open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StableStems.Range using (module Stem)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; isPropBound; source-bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.GroupImageBound using (extension-from-lift)
open import EighthClassification using (eighth-stem)
open import MarkedSeventh using (seventh-stem)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import SixteenNineExact
open import SixteenNineSize using (exponent; module Charts)
open import SixteenFifthMono using (injective)
open import SixteenSelectedCharts using (twenty-four-eight)
open import SixteenEleven using (twenty-seven-eleven; module Line)
open BinaryCyclicCharts public using (Four; base)

private
  module Pick = Charts (All.nine complete 4) twenty-four-eight using (family)

  abstract
    small : Bound 4 (fst (Stem.G 8 9))
    small = equivalence-bound
      (compEquiv (isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {2}))) (fst (eighth-stem 9)))
      (fin-bound 4)

    upper : (k : ℕ) → ImageBound k (fst E₉) → Bound (k · 4) (fst A₉)
    upper k b = T.rec (isPropBound _ _) (λ { (h , p) →
      let module J = On h p in extension-from-lift idGroupHom E₉ {m = k} {n = 4}
        (fst J.boundary) b J.previous (source-bound (fst J.boundary) small) }) extension

  module M = BinaryCyclicCharts.At (π'-comm 23 {A = S₊∙ 9}) (π'-comm 24 {A = S₊∙ 10})
    E₉ E₁₀ P₁₀ 239 120 refl (seventh-stem 10) twenty-seven-eleven
    kernel killed exponent (Pick.family injective) upper
    using (module Right; module S; all; left; monic; stable)

abstract
  whitehead : isInjective P₁₀
  whitehead = T.rec (isPropIsInjective P₁₀)
    (λ { (h , p) → M.monic (H h) (On.annihilate h p) (At.doubles h p) }) extension

private module R = M.Right whitehead using (cyclic; right; suspension)

twenty-five-nine : GroupEquiv Four A₉
twenty-five-nine = M.left

twenty-six-ten : GroupEquiv (C 240 ⊕ C 2) A₁₀
twenty-six-ten = R.right

abstract
  projects : fst E₁₀ (fst E₉ (fst (fst twenty-five-nine) base)) ≡ Line.generator
  projects = M.stable

  cyclic : (k : Fin 240) → fst (fst twenty-six-ten) (k , fzero) ≡
    fst P₁₀ (fst (fst (seventh-stem 10)) k)
  cyclic = R.cyclic

  suspension : fst (fst twenty-six-ten) (fzero , fone) ≡ fst E₉ (fst (fst twenty-five-nine) base)
  suspension = R.suspension

-- The cardinal information used by the next James column.
sixteen-elements : Fin 16 ≃ fst A₉
sixteen-elements = M.all

abstract
  suspension-bound : ImageBound 4 (fst E₉)
  suspension-bound = M.S.bound

  eighth-bound : Bound 4 (fst (Stem.G 8 9))
  eighth-bound = small
