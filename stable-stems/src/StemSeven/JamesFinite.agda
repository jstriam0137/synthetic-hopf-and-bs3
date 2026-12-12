{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (+-comm)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn
import Cubical.HITs.SequentialColimit as Colim
import Cubical.HITs.James.Inductive.Base as Word
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import HopfKernel.AttachmentKernel using (post-injective)
import StemSeven.JamesReading as J

private
  module Stage = J.J₂.Stage
  module Read = J.J₂.LoopComparison 4 (sphereConnected 4) (isConnectedSubtr 2 3 (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))
  word : typ J.stage → Stage.𝕁 3
  word = Word.incl ∘ fst J.J₂.C≃J₂

three : Pointed₀
three = Stage.𝕁 3 , word (pt J.stage)

to-three : J.Q.fib →∙ three
to-three = (word ∘ fst) , refl

private
  conn = sphereConnected 4
  into-colim = Stage.inl∞ 4 conn 3

  step : (s : typ J.stage) →
    fst Read.∞≃Ω (into-colim (word s)) ≡ fst J.read-word s
  step s = cong (fst Read.∞≃Ω) (sym (Colim.push (fst J.J₂.C≃J₂ s)))

read-three : three →∙ Ω (S₊∙ 5)
read-three = (fst Read.∞≃Ω ∘ into-colim) , step (pt J.stage) ∙ snd J.read-word

read-three-connected : isConnectedFun 16 (fst read-three)
read-three-connected = isConnectedComp _ _ 16 (isEquiv→isConnected _ (snd Read.∞≃Ω) 16)
  (Stage.isConnectedInl 4 conn 3)

read-agrees : read-three ∘∙ to-three ≡ J.realize
read-agrees = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (step ∘ fst))

private
  h = π'∘∙Hom 10 to-three
  read = π'∘∙Hom 10 read-three
  real = π'∘∙Hom 10 J.realize

  compose : (u : π' 11 J.Q.fib) → fst read (fst h u) ≡ fst real u
  compose = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
    (sym (∘∙-assoc read-three to-three f) ∙ cong (_∘∙ f) read-agrees)

-- Reading words of length at most three detects precisely which classes
-- in π₁₁ of the relative fibre vanish in the whole loop space.
real-zero→three-zero : (u : π' 11 J.Q.fib) → fst real u ≡ 1π' 11 → fst h u ≡ 1π' 11
real-zero→three-zero u zero = post-injective 10 read-three
  (isConnectedFunSubtr 13 3 _ read-three-connected) (fst h u) (compose u ∙ zero)

three-zero→real-zero : (u : π' 11 J.Q.fib) → fst h u ≡ 1π' 11 → fst real u ≡ 1π' 11
three-zero→real-zero u zero = sym (compose u) ∙ cong (fst read) zero ∙ IsGroupHom.pres1 (snd read)
