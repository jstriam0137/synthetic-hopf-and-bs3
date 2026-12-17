{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CubicJamesMap where

-- The third James map for ΩS⁵. Its restriction to the top disk of
-- J₃(S⁴) has a right inverse after identifying the codomain by suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; isoToEquiv)
open import Cubical.Foundations.Equiv using (equivToIso; idEquiv; secEq)
open import Cubical.Data.Nat using (+-comm)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp using (toSuspPointed; suspFun; north; south; merid)
open import Cubical.HITs.SmashProduct using (⋀≃; ⋀→Homogeneous≡)
import Cubical.HITs.James.LoopSuspEquiv as Loop
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import StemSeven.JamesDimension using (dim-stage₂)
open import StemSeven.JamesMixedBoundary using (Cone; frame; collapse)
import StemSeven.JamesTopSmash as S
import StemSeven.JamesTopDisk as D
import StemSeven.JamesCone as C
import StemSeven.JamesProduct as W
import StemSeven.JamesBoundary as B
import StemSeven.JamesFinite as F
import OrderedJamesTriples

X = Ω (S₊∙ 5)
Z = Ω (S₊∙ 13)
η = toSuspPointed (S₊∙ 12)
realize : Cone → typ X
realize = fst F.read-three ∘ frame

private
  chart : Iso (typ S.Triple) (S₊ 12)
  chart = compIso (equivToIso (⋀≃ (idEquiv _ , refl)
    (isoToEquiv (SphereSmashIso 4 4) , refl))) (SphereSmashIso 4 8)
  test : S.Triple →∙ Z
  test = (fst η ∘ Iso.fun chart) , snd η
  module Words = OrderedJamesTriples.On S.X (S₊∙ 13) test
  words = Loop.ΩΣ≃J S.X (isConnectedSubtr 2 3
    (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))

import Cubical.HITs.James.Base as Word
private
  abstract
    parse : typ X → Word.James S.X
    parse = fst words
    empty-word : parse refl ≡ Word.[]
    empty-word = refl
    decode : (w : B.Stage.𝕁 3) → parse (fst F.read-three w) ≡ W.as-words w
    decode w = secEq words (W.as-words w)

    triples : Word.James S.X → typ Z
    triples = Words.triples
    unit : triples Word.[] ≡ refl
    unit = refl
    three : (x y z : S₊ 4) → triples (W.word₃ (x , y , z)) ≡ fst test (S.products (x , y , z))
    three = Words.three

cubic : X →∙ Z
cubic = (triples ∘ parse) , cong triples empty-word ∙ unit

private
  read : B.Stage.𝕁 3 → typ Z
  read = fst cubic ∘ fst F.read-three

  letters : (x y z : S₊ 4) → read (W.finite-word (x , y , z)) ≡
    fst test (S.products (x , y , z))
  letters x y z = cong triples (decode (W.finite-word (x , y , z))
    ∙ W.three-letters-agree (x , y , z)) ∙ three x y z

  Factors : Type₀
  Factors = Σ[ f ∈ (typ D.Q → typ Z) ] ((w : B.Stage.𝕁 3) → f (S.cell 2 w) ≡ read w)

  factors : T.∥ Factors ∥₁
  factors = T.map descend (dim-stage₂ (λ w → refl ≡ read (I.incl w)) (λ w →
    isConnectedSubtr 9 3 (isConnectedPath 12 (isConnectedPath 13 (sphereConnected 13) _ _) _ _)))
    where
    descend : ((w : B.Stage.𝕁 2) → refl ≡ read (I.incl w)) → Factors
    descend p = f , λ _ → refl
      where
      f : typ D.Q → typ Z
      f (P.inl _) = refl
      f (P.inr w) = read w
      f (P.push w i) = p w i

  matches : (c : Factors) → fst c ∘ fst S.triple ≡ fst test
  matches (f , p) = ⋀→Homogeneous≡ {A = S.X} {B = S.Double} (isHomogeneousPath _ _)
    (λ x t → funExt⁻ (extend x) t)
    where
    extend : (x : S₊ 4) → (λ t → f (fst S.triple (P.inr (x , t)))) ≡ (λ t → fst test (P.inr (x , t)))
    extend x = ⋀→Homogeneous≡ {A = S.X} {B = S.X} (isHomogeneousPath _ _)
      (λ y z → p (W.finite-word (x , y , z)) ∙ letters x y z)

Reading : Type₀
Reading = Σ[ r ∈ (S₊ 12 → typ Z) ] Σ[ a ∈ (S₊ 11 → S₊ 11) ]
  ((fst cubic ∘ realize ≡ r ∘ collapse) × (r ∘ suspFun a ≡ fst η))

top : T.∥ Reading ∥₁
top = T.map2 use factors (D.top-covers-twelve (fst S.triple ∘ Iso.inv chart))
  where
  same : (z : S₊ 12) → C.top-sphere z ≡ D.top z
  same north = refl
  same south = refl
  same (merid x i) = refl

  use : Factors → (Σ[ a ∈ (S₊ 11 → S₊ 11) ] (D.top ∘ suspFun a ≡ fst S.triple ∘ Iso.inv chart)) →
    Reading
  use (f , p) (a , eq) = f ∘ D.top , a ,
    (funExt (λ x → sym (p (frame x))) ∙ cong (f ∘_) C.frame-collapse
      ∙ funExt (λ x → cong f (same (collapse x)))) ,
    funExt λ z → cong f (funExt⁻ eq z) ∙ funExt⁻ (matches (f , p)) (Iso.inv chart z)
      ∙ cong (fst η) (Iso.sec chart z)
