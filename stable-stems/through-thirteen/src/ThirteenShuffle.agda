{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenShuffle where

-- Adjacent Toda brackets of four composable α₁'s. The left bracket
-- is a singleton. This suffices to evaluate postcomposition on the
-- entire right bracket, even without choosing a nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspendedClasses using (normalize)
open import HigherStems.HopfPrimary using (module Three)
open import TenthSuspensions using (A)
open import TenthUnstable using (β₁₀)
open import BetaOne as B using (α₁)
open import ThirteenSeven using (A₇)
open import ThirteenAlphaBeta using (low; post)
import NineSpectrumShuffle
import TodaIndeterminacy
import TodaSuspension
import TodaPairRaise
import HigherStems.Toda as Toda
import BetaSeven as L
open ST using (∣_∣₂)

module Right = Toda.Bracket (α₁ 5) (α₁ 8) (α₁ 11)
private
  module X = GroupStr (snd A₇)
  module Y = GroupStr (snd (A 10))
  module S = NineSpectrumShuffle.At (α₁ 2) (α₁ 5) (α₁ 8) (α₁ 11)
  module LeftC = TodaIndeterminacy.Spheres (α₁ 2) (α₁ 5) (α₁ 8)
  module RightC = TodaIndeterminacy.Spheres (α₁ 5) (α₁ 8) (α₁ 11)
  module Raise = TodaPairRaise.Twice (α₁ 2) (α₁ 5) (α₁ 8) (α₁ 3) (α₁ 6) (α₁ 9)
    (α₁ 4) (α₁ 7) (α₁ 10)
  module Last = TodaSuspension.Between (α₁ 4) (α₁ 7) (α₁ 10)

  opaque
    step : (k : ℕ) → ∣ suspFun∙ (fst (α₁ k)) ∣₂ ≡ ∣ α₁ (suc k) ∣₂
    step k = cong ∣_∣₂ (normalize (Three.index k) (α₁ k)) ∙ B.step k

    left : (p : S.L.Left) (q : S.L.Right) → L.β₁ ≡ S.L.value p q
    left p q = cong fst (isContr→isProp L.singleton L.mark (L.Bracket.from-choices (p , q))) ∙ sym (LeftC.compare p q)

βα : fst A₇
βα = ST.map (_∘∙ α₁ 12) L.β₁

opaque
  member : Right.Member (Y.inv β₁₀)
  member = Last.member-at (α₁ 5) (α₁ 8) (α₁ 11) (step 4) (step 7) (step 10) _
    (Raise.send (step 2) (step 5) (step 8) (step 3) (step 6) (step 9) _ (snd L.mark))

  shuffle : (x : fst (A 10)) → Right.Member x → βα ≡ X.inv (fst post x)
  shuffle x m = T.rec2 (X.is-set _ _)
    (λ { ((p , _) , _) ((q , r) , e) →
      cong (ST.map (_∘∙ α₁ 12)) (left p q)
      ∙ cong (ST.map ((S.L.extension p ∘∙ S.L.coextension q) ∘∙_)) (sym (B.step 11))
      ∙ S.With.shuffle p q r (isConnectedSubtr 3 5 (sphereConnected 7))
      ∙ cong X.inv (cong (fst post) (RightC.compare q r ∙ e)) })
    (snd L.mark) m

  commute : βα ≡ low
  commute = shuffle _ member ∙ cong X.inv (IsGroupHom.presinv (snd post) β₁₀)
    ∙ GroupTheory.invInv A₇ low

  all : (x : fst (A 10)) → Right.Member x → fst post x ≡ X.inv low
  all x m = sym (GroupTheory.invInv A₇ (fst post x)) ∙ cong X.inv (sym (shuffle x m) ∙ commute)
