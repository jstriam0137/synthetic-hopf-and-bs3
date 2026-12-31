{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EpsilonEightImage where

-- Right composition by ση kills every ε₃. Consequently the
-- composite ε₃α, for α in the eighth stem, is zero or ε₃ν̄₁₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import LowProducts using (ν; η)
open import SuspensionComposition using (iterate; module Post)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import ThreeByThree using (send; Period)
import EighthClassification as Eight
import EpsilonSigma
import NuBar as N
import HopfProducts as HP
import TodaIndeterminacy
import StableTodaLift
import HigherStems.Toda as Toda
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

G = π'Gr 18 (S₊∙ 11)
H = π'Gr 18 (S₊∙ 3)
E = iterate 17 9 1
bar = fst E N.ν̄
module B = Toda.Bracket (ν 6) (η 11) (ν 10)
private
  module A = GroupStr (snd G)
  module C = GroupStr (snd H)
  module L = StableTodaLift.Raise N.ν₁₀ N.η₁₃ N.ν₁₄
  module T = TodaIndeterminacy.Spheres N.ν₁₀ N.η₁₃ N.ν₁₄
  e = Eight.eighth-stem 1

abstract
  period : Period 2 G bar
  period = send {n = 2} E N.ν̄ N.twice

  bracket : B.Member bar
  bracket = subst B.Member (sym inv)
    (L.odd 0 N.ν̄ (transport (T.agree N.ν̄) N.member))
    where
    inv : bar ≡ A.inv bar
    inv = GroupTheory.invUniqueR G (cong (bar A.·_) (sym (A.·IdR bar)) ∙ period)

module With (g : S₊∙ 11 →∙ S₊∙ 3) where
  post = π'∘∙Hom 18 g
  value = fst post bar

  private
    abstract
      vanishes : isInKer post (fst (fst e) Eight.e₂)
      vanishes = cong (fst post) (Eight.eighth-stem-at-second 1
        ∙ Post.natural 17 16 9 (σ 1) 1 ∣ HP.η₁₇ ∣₂)
        ∙ cong ∣_∣₂ (sym (∘∙-assoc g (σ 2) (η 15)))
        ∙ cong (fst (Pre.With.At.by (η 14) (S₊∙ 3))) (EpsilonSigma.at-three ∣ g ∣₂)
        ∙ pres1 (snd (Pre.With.At.by (η 14) (S₊∙ 3)))

      cases : (i j : Fin 2) → isInKer post (fst (fst e) (i , j)) ⊎
        (fst post (fst (fst e) (i , j)) ≡ value)
      cases (0 , _) (0 , _) = Sum.inl (cong (fst post) (pres1 (snd e)) ∙ pres1 (snd post))
      cases (1 , _) (0 , _) = Sum.inr (cong (fst post) (Eight.eighth-stem-at-first 1))
      cases (0 , _) (1 , _) = Sum.inl vanishes
      cases (1 , _) (1 , _) = Sum.inr
        (cong (fst post) (pres· (snd e) Eight.e₁ Eight.e₂)
          ∙ pres· (snd post) _ _ ∙ cong₂ C._·_
            (cong (fst post) (Eight.eighth-stem-at-first 1)) vanishes ∙ C.·IdR value)
      cases (2 , ()) _
      cases _ (2 , ())

  abstract
    image : (w : fst G) → isInKer post w ⊎ (fst post w ≡ value)
    image w = subst (λ u → isInKer post u ⊎ (fst post u ≡ value)) (secEq (fst e) w)
      (cases (fst i) (snd i))
      where
      i : fst Eight.Klein
      i = invEq (fst e) w
