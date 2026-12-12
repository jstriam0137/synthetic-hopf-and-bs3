{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherLoopTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import StemSeven.CircleExponents using (Exponent; five)
open import StemSeven.NineRunExcision using (up-exp)
open import StableStems.Range using (module Stem)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
import HigherLoopCell as Cells

B = (Ω^ 6) (S₊∙ 9)
Y = Ω B
W = typ Y

private
  conn : (n k : ℕ) {A : Pointed₀} → isConnected (n + k) (typ A) →
    isConnected k (typ ((Ω^ n) A))
  conn zero k c = c
  conn (suc n) k {A} c = isConnectedPath k (conn n (suc k) {A}
    (subst (λ d → isConnected d (typ A)) (sym (+-suc n k)) c)) _ _

  shift : (n : ℕ) (A : Pointed₀) → π'Gr n (Ω A) ≡ π'Gr (suc n) A
  shift n A = fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr n (Ω A)))
    ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (GrIso-πΩ-π {A = A} n))
    ∙ sym (fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr (suc n) A)))

  shift-all : (m n : ℕ) → π'Gr n ((Ω^ m) (S₊∙ 9)) ≡ π'Gr (m + n) (S₊∙ 9)
  shift-all zero n = refl
  shift-all (suc m) n = shift n ((Ω^ m) (S₊∙ 9)) ∙ shift-all m (suc n)
    ∙ cong (λ j → π'Gr j (S₊∙ 9)) (+-suc m n)

  abstract
    e : Exponent 2 (π'Gr 10 (S₊∙ 9))
    e = up-exp 7 9 2 (5 , refl) {S₊∙ 8} (sphereConnected 8)
      (up-exp 6 8 2 (4 , refl) {S₊∙ 7} (sphereConnected 7)
      (up-exp 5 7 2 (3 , refl) {S₊∙ 6} (sphereConnected 6)
      (up-exp 4 6 2 (2 , refl) {S₊∙ 5} (sphereConnected 5)
      (up-exp 3 5 2 (1 , refl) {S₊∙ 4} (sphereConnected 4)
      (up-exp 2 4 2 (0 , refl) {S₊∙ 3} (sphereConnected 3) five)))))

    four : Exponent 2 (π'Gr 3 Y)
    four = subst (Exponent 2) (sym (shift-all 7 3)) e

    six : isContr (π' 11 (S₊∙ 7)) → isContr (π' 6 Y)
    six e₄ = subst (λ G → isContr (fst G)) (sym (shift-all 7 5))
      (isOfHLevelRespectEquiv 0 (fst (Stem.step 4 2))
        (isOfHLevelRespectEquiv 0 (fst (Stem.step 4 1)) e₄))

abstract
  loose : (y : W) → T.∥ y ≡ refl ∥₁
  loose y = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
    (conn 7 2 {S₊∙ 9} (isConnectedSubtr 9 1 (sphereConnected 9))) y refl))

module Test = Cells.At B loose
open Test public using (twice)
module On (e₄ : isContr (π' 11 (S₊∙ 7))) where
  open Test.With four (six e₄) public using (vanishing)
