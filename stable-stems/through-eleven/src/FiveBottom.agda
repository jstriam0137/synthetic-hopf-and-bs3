{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveBottom where

-- The fourth attaching map dies after doubling. Coextending a
-- degree-two class therefore gives a spherical representative in
-- dimension five, with degree exactly two after collapse.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (suspFunIdFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.MiddleOrder using (Degree)
open import StemSeven.CircleExponents using (four)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.SphereCoextension using (module Over)
open import StemSeven.EtaPre using (module With)
import StemSeven.LowExcision as Ex

private
  G = π'Gr 3 (S₊∙ 4)
  H = π'Gr 4 (S₊∙ 5)
  E = suspMapπ'Hom {A = S₊∙ 4} 3
  one = ∣ idfun∙ (S₊∙ 4) ∣₂
  twice = pos 2 ℤ[ G ]· one

  abstract
    suspended : fst E twice ≡ pos 2 ℤ[ H ]· ∣ idfun∙ (S₊∙ 5) ∣₂
    suspended = homPresℤ· E one (pos 2) ∙ cong (pos 2 ℤ[ H ]·_)
      (cong ∣_∣₂ (sym (With.to-normal (idfun∙ (S₊∙ 4))) ∙ ΣPathP (suspFunIdFun , refl)))

module On (e : Enhanced) where
  open Enhanced e
  X = P.cofib∙ a₃
  Y = P.cofib∙ a₄
  project : Y →∙ S₊∙ 5
  project = collapse , refl

  private
    module B = Ex.On 2 2 (S₊∙ 3) a₃ (sphereConnected 3)
    module U = B.At 3 2 (1 , refl) four

    abstract
      connected₄ : isConnected 3 (typ X)
      connected₄ = isConnectedCofib 1 (isConnectedFunCancel' a₃ (λ _ → tt) 2
        (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 (sphereConnected 3)))
        (isConnected→isConnectedFun 2 (isConnectedSubtr 2 2 (sphereConnected 3))))

      dies : (p : a₄ (ptSn 4) ≡ pt X) → fst (π'∘∙Hom 3 (a₄ , p)) twice ≡ 1π' 4
      dies p = homPresℤ· (π'∘∙Hom 3 (a₄ , p)) one (pos 2)
        ∙ cong (pos 2 ℤ[ U.G ]·_) (cong ∣_∣₂ (∘∙-idˡ (a₄ , p)))
        ∙ U.free (a₄ , p) (r₄ (P.inl tt))
          (λ z → sym (e₄ (a₄ z)) ∙ sym (cong r₄ (P.push z)))

  abstract
    based : T.∥ Σ[ b ∈ S₊∙ 5 →∙ Y ] (∣ project ∘∙ b ∣₂ ≡ pos 2 ℤ[ H ]· ∣ idfun∙ (S₊∙ 5) ∣₂) ∥₁
    based = Tr.rec T.squash₁ (λ p → T.map
      (λ { (g , h) → g , h ∙ suspended }) (Over.extend {m = 3} (a₄ , p) twice (dies p)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 connected₄) (a₄ (ptSn 4)) (pt X)))

    lift-two : T.∥ Σ[ b ∈ (S₊ 5 → P.cofib a₄) ]
      Σ[ p ∈ collapse (b (ptSn 5)) ≡ ptSn 5 ] Degree 4 (collapse ∘ b , p) 2 ∥₁
    lift-two = T.map (λ { (b , d) → fst b , snd (project ∘∙ b) , pos 2 , refl , d }) based
