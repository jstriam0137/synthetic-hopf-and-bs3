{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdRealization where

-- Realize the two secondary classes on J₂(S⁴) as a pair of Toda
-- brackets on S⁵. Both signs reverse under adjunction. The signs
-- then agree through four more suspensions and cancel in the sum.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspensionComposition using (iterate)
open import SuspendedClasses using (pointed)
open import StemSeven.DoubleThree using (double)
open import SevenFibreHopf using (module Adj)
open import BetaOne using (α₁)
open import RimInjection using (b)
open import ThirdStageRaise using (step)
import ThirdStageRaise as Rise
import StemSeven.JamesReading as J
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import TodaAdjunction
import TodaPairRaise
import ThirdSigned as Signed

G = π'Gr 10 J.stage
read = π'∘∙Hom 10 J.read-word
evaluate = compGroupHom read (Adj.up (S₊∙ 4) 10)
stable = iterate 11 4 4
H = π'Gr 15 (S₊∙ 9)

private
  open IsGroupHom
  module A = GroupStr (snd G)
  module B = GroupStr (snd (π'Gr 11 (S₊∙ 5)))
  module C = GroupStr (snd H)
  module R = Toda.Bracket (α₁ 0) (α₁ 3) (degree 10 3)
  module M = Toda.Bracket (α₁ 0) (degree 7 3) (α₁ 3)
  module D = J.M.InDegree 6

  abstract
    right : (x : π' 12 (S₊∙ 5)) → R.Member x → Rise.R'.Member (fst stable x)
    right x p = Rise.right _
      (TodaPairRaise.Twice.send (α₁ 0) (α₁ 3) (degree 10 3)
        (α₁ 1) (α₁ 4) (degree 11 3) (α₁ 2) (α₁ 5) (degree 12 3)
        (step 0) (step 3) (ordinary-degree-class 10 3)
        (step 1) (step 4) (ordinary-degree-class 11 3) x p)

    middle : (x : π' 12 (S₊∙ 5)) → M.Member x → Rise.M'.Member (fst stable x)
    middle x p = Rise.middle _
      (TodaPairRaise.Twice.send (α₁ 0) (degree 7 3) (α₁ 3)
        (α₁ 1) (degree 8 3) (α₁ 4) (α₁ 2) (degree 9 3) (α₁ 5)
        (step 0) (ordinary-degree-class 7 3) (step 3)
        (step 1) (ordinary-degree-class 8 3) (step 4) x p)

    pair : (x z : fst G) →
      R.Member (B.inv (fst evaluate x)) → M.Member (B.inv (fst evaluate z)) →
      fst Signed.read (fst stable (fst evaluate (x A.· z))) ≡ 1π' 16
    pair x z p q = sym (GroupTheory.invInv H _)
      ∙ cong C.inv (sym (presinv (snd Signed.read) _)
        ∙ cong (fst Signed.read)
          (sym (presinv (snd stable) _)
          ∙ cong (fst stable) (cong B.inv (pres· (snd evaluate) x z)
            ∙ GroupTheory.invDistr (π'Gr 11 (S₊∙ 5)) _ _
            ∙ π'-comm 10 {A = S₊∙ 5} _ _)
          ∙ pres· (snd stable) _ _)
        ∙ Signed.post (_ , right _ p) (_ , middle _ q))
      ∙ GroupTheory.inv1g H

module At (a : S₊∙ 6 →∙ S₊∙ 3) (raised : fst double ∣ a ∣₂ ≡ ∣ α₁ 0 ∣₂) where
  f = suspMap 5 a
  y = b ∘∙ f
  module U = Toda.Bracket y (α₁ 2) (degree 9 3)
  module V = Toda.Bracket y (degree 6 3) (α₁ 2)

  private
    u = J.read-word ∘∙ y
    module RU = Natural.Post J.read-word y (α₁ 2) (degree 9 3)
    module RV = Natural.Post J.read-word y (degree 6 3) (α₁ 2)
    module SU = TodaAdjunction.On (S₊∙ 4) u (α₁ 2) (degree 9 3)
      (α₁ 0) (α₁ 3) (degree 10 3)
    module SV = TodaAdjunction.On (S₊∙ 4) u (degree 6 3) (α₁ 2)
      (α₁ 0) (degree 7 3) (α₁ 3)

    abstract
      value : ∣ botᵣ {A = S₊∙ 4} 7 u ∣₂ ≡ ∣ α₁ 0 ∣₂
      value = cong (fst (Adj.up (S₊∙ 4) 6))
        (pointed (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
          u (J.M.read ∘∙ (J.M.bottom ∘∙ f)) refl)
        ∙ D.realize-bottom ∣ f ∣₂ ∙ raised

      on-U : (v : U.Candidate) → R.Member (B.inv (fst evaluate (fst v)))
      on-U (x , p) = SU.send value (step 2) (ordinary-degree-class 9 3) _ (RU.member x p)

      on-V : (v : V.Candidate) → M.Member (B.inv (fst evaluate (fst v)))
      on-V (x , p) = SV.send value (ordinary-degree-class 6 3) (step 2) _ (RV.member x p)

  abstract
    post : (u : U.Candidate) (v : V.Candidate) →
      pos 80 ℤ[ H ]· fst stable (fst evaluate (fst u A.· fst v)) ≡ 1π' 16
    post u v = pair (fst u) (fst v) (on-U u) (on-V v)
