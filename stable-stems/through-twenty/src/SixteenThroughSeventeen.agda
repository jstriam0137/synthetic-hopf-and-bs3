{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenThroughSeventeen where

-- The two extra involutions on S¹⁶ are measured by H₁₅ on
-- suspensions and the Toda value of H₁₆. Only the latter requires
-- a merely chosen splitting of the extension.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import EtaStarSixteen as Star

private module SixteenStarPeriod where
  -- Every member of ⟨σ,2σ,η⟩ is killed by 2. The order-two test
  -- uses the ninth stem for the indeterminacy and σ²η = 0 for
  -- the chosen value of the companion bracket.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
  open import StableStems.Range using (module Stem)
  open import StableStems.ClassicalLow using (first)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SixClassification using (P)
  open import DyadicPowers using (module Op)
  open import FiniteBinaryExtensions using (Two)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (η)
  open import HigherStems.ScalarComposition using (source-degree; degree)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  import HigherStems.Toda as Br
  import TodaIndeterminacy
  import SixteenSigmaEta as Q
  import NineClassification
  import TodaDoublePeriod
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    module A = Stem 9
    module B = Stem 15
    module F = GroupStr (snd (ℤGroup/ 2))
    module E = GroupStr (snd (Stem.G 1 27))
    module D = TodaDoublePeriod.At 28 (σ 7) (σ 14) (η 27)
      using (module A; module Suspended; module X; InBracket; a)
    module Y = GroupStr (snd (π'Gr 29 (S₊∙ 23)))
    module L = TodaIndeterminacy.Spheres (σ 7) D.a (η 27) using (agree)

    abstract
      bit : Two (ℤGroup/ 2)
      bit = ℤ/2-elim {A = λ x → (x F.· x) ≡ F.1g} refl refl

      by-chart : GroupEquiv P (A.G 12) → Two (A.G 12)
      by-chart e x = sym (cong (Op.twice (A.G 12)) (secEq (fst e) x))
        ∙ sym (pres· (snd e) y y) ∙ cong (fst (fst e)) (small y) ∙ pres1 (snd e)
        where
        y : fst P
        y = invEq (fst e) x
        small : Two P
        small (u , v , w) = ≡-× (bit u) (≡-× (bit v) (bit w))

      nine : Two (A.G 12)
      nine x = T.rec (ST.squash₂ _ _) (λ e → by-chart e x) (NineClassification.Basis.classified 12)

      eta : E._·_ ∣ η 27 ∣₂ ∣ η 27 ∣₂ ≡ E.1g
      eta = cong (∣ η 27 ∣₂ E.·_) (sym (E.·IdR ∣ η 27 ∣₂)) ∙ Chart.period 1 _ (first 27) ∣ η 27 ∣₂

      same : ∣ σ 14 ∘∙ degree 29 2 ∣₂ ≡ ∣ D.a ∣₂
      same = source-degree 29 2 (σ 14) ∙ cong (∣ σ 14 ∣₂ Y.·_) (Y.·IdR ∣ σ 14 ∣₂)
        ∙ sym (cong ∣_∣₂ (D.A.double (σ 14)))

      member : (x : Star.Star.Classes) → Star.Star.Member x → D.InBracket x
      member x m = T.rec T.squash₁ (λ p → subst (λ z → z) (sym (L.agree x))
        (subst (λ g → Br.Bracket.Member (σ 7) g (η 27) x) p m)) (Iso.fun ST.PathIdTrunc₀Iso same)

  abstract
    twice : (x : Star.Star.Classes) → Star.Star.Member x → D.X.twice x ≡ D.X.1g
    twice x m = D.Suspended.twice (η 26) refl (isConnectedSubtr 3 14 (sphereConnected 16))
      eta nine (Q.R.Vanishing.zero Q.sq Q.zero) x (member x m)

open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)

private module SixteenStarSplit where
  -- The Toda class on S¹⁶ has order two and Hopf value η. It splits
  -- off a final copy of C₂ from the suspension image of S¹⁵.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sum as Sum using ()
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.ClassicalLow using (first; first-at-one)
  open import LowProducts using (η)
  open import StemThree.CyclicPower using (module Generated)
  open import PlaneComplement using (Bit; one; both)
  open import SixteenUpperParity using (A₁₅)
  open import SeventeenSection using (A₁₆; module Fifteen; E₁₅; H₁₆)
  import SixteenUpperKernels as Kernel
  module Period = SixteenStarPeriod
  import SplitThroughKernel as Split
  open IsGroupHom
  open ST using (∣_∣₂)

  module At (x : fst A₁₆) (m : Star.Star.Member x) (t : fst H₁₆ x ≡ ∣ η 26 ∣₂) where
    private
      module A = GroupStr (snd A₁₆)
      r = first 26

      abstract
        order : pos 2 ℤ[ A₁₆ ]· x ≡ A.1g
        order = cong (x A.·_) (A.·IdR x) ∙ Period.twice x m

      i = Generated.hom A₁₆ x 1 order
      s = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv r)) i

      abstract
        triangle : (z : fst Bit) → fst H₁₆ (fst i z) ≡ fst (fst r) z
        triangle z = Sum.rec
          (λ q → cong (fst (compGroupHom i H₁₆)) q ∙ pres1 (snd (compGroupHom i H₁₆))
            ∙ sym (pres1 (snd r)) ∙ cong (fst (fst r)) (sym q))
          (λ q → cong (fst H₁₆) (cong (fst i) q ∙ A.·IdR x)
            ∙ t ∙ sym (first-at-one 26) ∙ cong (fst (fst r)) (sym q)) (both z)

        section : (y : fst Fifteen.Z) → fst H₁₆ (fst s y) ≡ y
        section y = triangle (invEq (fst r) y) ∙ secEq (fst r) y

      module S = Split.Split (π'-comm 30 {A = S₊∙ 16}) E₁₅ H₁₆ s
        (isInjective→isMono E₁₅ Kernel.fifteen) Fifteen.suspends Fifteen.exact section using (chart)

    chart : GroupEquiv (DirProd A₁₅ Bit) A₁₆
    chart = compGroupEquiv (GroupEquivDirProd idGroupEquiv r) S.chart

open import StableStems.Range using (module Stem)
open import PlaneComplement using (Bit; Plane)
open import SeventeenSection using (A₁₆)
import SixteenThroughTwelve

import FifteenSquareLive

module Given (stable : GroupEquiv Plane (Stem.G 16 0)) where
  open SixteenThroughTwelve.Given stable public
  Four = DirProd (DirProd Bit Plane) Bit

  module At (o : Star.Output) where
    module A = SixteenStarSplit.At (fst o) (fst (snd o)) (snd (snd o))
    chart : GroupEquiv Four A₁₆
    chart = compGroupEquiv (GroupEquivDirProd thirty-one-fifteen idGroupEquiv) A.chart

  abstract
    thirty-two-sixteen : T.∥ GroupEquiv Four A₁₆ ∥₁
    thirty-two-sixteen = T.map At.chart (Star.At.exists FifteenSquareLive.nonzero)
