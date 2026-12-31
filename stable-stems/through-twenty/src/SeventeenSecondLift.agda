{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenSecondLift where

-- μ₃ has Hopf image σ‴ and order two. Moving the first entry
-- of the fifth-sphere bracket through the James map therefore
-- lifts a marked representative of ρⁱᵛ. The Moore switch
-- calculation preserves its order on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import ThreeByThree using (send; Period)
open import Cubical.Data.Sigma using (_×_)
import MooreBracketPeriod
open import SeventeenSuspension using (G)
open import UnstableClient using (twelve-five)
open import ThirdJamesMark using (module L)
open import JamesTest using (James; Agreement)
open import MuClassification using (Candidate; module Candidate; james-value; exists)
open import FifteenFifthBracket using (Witness; lifted)
import CyclicInvolutionMatch
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import NinthStemCandidate as N
import FifthBracketInput
import FifthInvolution as V
import NineGeometric as Geo
open S using (∣_∣₂)

private
  U = π'Gr 10 (Ω (S₊∙ 3))
  d = degree 10 2
  abstract
    involution : Geo.target ≡ V.u
    involution = CyclicInvolutionMatch.At.unique 29 twelve-five 15 refl _ V.u
      Geo.twice V.order Geo.nonzero V.nonzero

module At (h : James) (p : Agreement h) where
  H = L.H h 18
  Hits = T.∥ Σ[ w ∈ Witness ] Σ[ y ∈ fst G ] (fst H y ≡ fst w) × Period 2 G y ∥₁
  private
    module With (c : Candidate) where
      f = botᵣ⁻ {A = S₊∙ 2} 11 (Candidate.μ₃ c)
      g = h ∘∙ f
      module P = Natural.Post h f d N.right-base using (class-map; member)
      module B = Toda.Bracket f d N.right-base using (Candidate; from-null-classes)
      module Order = MooreBracketPeriod.On (S₊∙ 3) f N.right-base using (period)

      abstract
        image : ∣ g ∣₂ ≡ fst (L.Target.down 10) V.u
        image = sym (Iso.ret (fst (L.Target.adj 10)) ∣ g ∣₂)
          ∙ cong (fst (L.Target.down 10)) (james-value h p c ∙ involution)

        possible : T.∥ B.Candidate ∥₁
        possible = B.from-null-classes (source-degree 10 2 f ∙ send {n = 2}
          (L.Source.down 10) ∣ Candidate.μ₃ c ∣₂ (Candidate.twice c)) FifthBracketInput.right

        hit : Hits
        hit = T.map (λ { (x , m) → lifted g image (P.class-map x) (P.member x m) ,
          fst (L.Source.up 18) x , cong (fst (L.Target.up 18))
            (cong (fst (π'∘∙Hom 18 h)) (Iso.ret (fst (L.Source.adj 18)) x)) ,
          send {n = 2} (L.Source.up 18) x (Order.period FifthBracketInput.test x m) }) possible

  abstract
    hit : Hits
    hit = T.rec T.squash₁ With.hit exists
