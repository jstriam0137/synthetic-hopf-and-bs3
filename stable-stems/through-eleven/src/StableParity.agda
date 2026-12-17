{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableParity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import ThreeByThree using (send; Period)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import PrimaryProjection using (Source)
open import ElevenStability using (Stable)
open import ThirdAxes using (up)
import ElevenComplete as C
open IsGroupHom

open import ElevenTwoBound using (module Small; module Detected)

-- Every odd residue mod 8 is its own inverse. This version also
-- returns a half in C₄ in the even case.
private
  R = ℤGroup/ 8
  twice : Fin 4 → Fin 8
  twice i = pos (fst i) ℤ[ R ]· (2 , tt)
  parity : (i : Fin 8) → (pos (fst i) ℤ[ R ]· i ≡ (1 , tt)) ⊎ (Σ[ j ∈ Fin 4 ] twice j ≡ i)
  parity (0 , _) = Sum.inr ((0 , tt) , toℕ-injective refl)
  parity (1 , _) = Sum.inl (toℕ-injective refl)
  parity (2 , _) = Sum.inr ((1 , tt) , toℕ-injective refl)
  parity (3 , _) = Sum.inl (toℕ-injective refl)
  parity (4 , _) = Sum.inr ((2 , tt) , toℕ-injective refl)
  parity (5 , _) = Sum.inl (toℕ-injective refl)
  parity (6 , _) = Sum.inr ((3 , tt) , toℕ-injective refl)
  parity (7 , _) = Sum.inl (toℕ-injective refl)
  parity (8 , ())

module At (d : C.Candidate) where
  module B = Detected.Complete C.Two.nonzero d C.Two.upper

  forget : GroupHom Small.group Stable
  fst forget = fst
  snd forget = makeIsGroupHom λ _ _ → refl
  embed = compGroupHom (GroupEquiv→GroupHom B.chart) forget

  abstract
    represents : (y : fst Stable) → Period 8 Stable y → Σ[ i ∈ Fin 8 ] fst embed i ≡ y
    represents y p = invEq (fst B.chart) (y , p) , cong fst (secEq (fst B.chart) (y , p))

    scale : (i : Fin 8) → fst embed i ≡ pos (fst i) ℤ[ Stable ]· fst d
    scale (0 , _) = refl
    scale (1 , _) = refl
    scale (2 , _) = refl
    scale (3 , _) = refl
    scale (4 , _) = refl
    scale (5 , _) = refl
    scale (6 , _) = refl
    scale (7 , _) = refl
    scale (8 , ())

    even : ¬ isInIm up (fst d) → (x : fst Source) → Period 8 Source x →
      Σ[ j ∈ Fin 4 ] pos (fst j) ℤ[ Stable ]· (pos 2 ℤ[ Stable ]· fst d) ≡ fst up x
    even blocked x p = choose (fst t) (snd t)
      where
      t : Σ[ i ∈ Fin 8 ] fst embed i ≡ fst up x
      t = represents (fst up x) (send {n = 8} up x p)
      choose : (i : Fin 8) → fst embed i ≡ fst up x →
        Σ[ j ∈ Fin 4 ] pos (fst j) ℤ[ Stable ]· (pos 2 ℤ[ Stable ]· fst d) ≡ fst up x
      choose i q = Sum.rec
        (λ r → Empty.rec (blocked T.∣ pos (fst i) ℤ[ Source ]· x ,
          homPresℤ· up x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Stable ]·_) (sym q)
          ∙ sym (homPresℤ· embed i (pos (fst i))) ∙ cong (fst embed) r ∙ B.mark ∣₁))
        (λ { (j , r) → j , sym (homPresℤ· embed (2 , tt) (pos (fst j))) ∙ cong (fst embed) r ∙ q })
        (parity i)
