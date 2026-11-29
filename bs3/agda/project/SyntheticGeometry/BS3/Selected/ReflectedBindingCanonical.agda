{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedBindingCanonical where

-- The reflected pole binding as a pure mapped source/Pair face, with
-- its exact source unit removal and the original native edge change.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.ReflectedBindingTailCanonical as Tail
import SyntheticGeometry.BS3.Selected.ReflectedSourceReadingCanonical as Source
import SyntheticGeometry.BS3.Selected.NativeAppendCoherence as Append

module Construction {ℓX ℓY ℓQ ℓZ ℓT}
  {X : Type ℓX} {Y : Type ℓY} {Q : Type ℓQ} {Z : Type ℓZ} {T : Type ℓT}
  (f : X → Y) (arc : Q → Y) (g : Y → Z)
  (read : Q → T) (merid : T → Z)
  (edge : (q : Q) → g (arc q) ≡ merid (read q))
  {a b : X} {d : Y} (v : Q) (c s : a ≡ b) (source : s ≡ c ∙ refl)
  (outgoing : f b ≡ arc v) (incoming : f a ≡ d) (turn : d ≡ arc v)
  (face : cong f c ∙ outgoing ≡ incoming ∙ turn) where

  module B = Tail.Construction f arc g read merid edge v c s source outgoing incoming turn face
  module S = Source.Reading g merid (read v) (cong f s) outgoing (edge v)
  module A = Append.Reading merid (read v) (edge v)
    (refl ∙ refl) (rUnit refl) ((refl ∙ refl) ∙ refl) (rUnit (refl ∙ refl))
  first = cong f s ∙ outgoing
  last = incoming ∙ turn
  K : f a ≡ arc v → g (f a) ≡ merid (read v)
  K q = cong g q ∙ edge v
  append : (q : f a ≡ arc v) → K q ≡ B.K q
  append q = cong (cong g q ∙_) A.append
  source-beta : B.A.source-reading ≡ S.word
  source-beta = refl
  movement : append first ∙ cong B.K B.frame ≡ cong K B.frame ∙ append last
  movement = sym (Square→compPath (λ t u → append (B.frame t) u))
  ending : append last ∙ B.N.simple ≡ cong (cong g last ∙_) A.prescribed
  ending = sym (congFunct (cong g last ∙_) A.append A.next)
    ∙ cong (cong (cong g last ∙_)) A.comparison

  simple : B.C.input s B.G.data′ ≡ B.C.output B.G.data′
  simple = S.prefix ∙ cong K B.frame ∙ cong (cong g last ∙_) A.prescribed
  normalize : B.A.image-with B.G.simple ≡ simple
  normalize = B.normalize
    ∙ cong (_∙ cong B.K B.frame ∙ B.N.simple) (source-beta ∙ S.normalize)
    ∙ sym (assoc S.prefix (append first) (cong B.K B.frame ∙ B.N.simple))
    ∙ cong (S.prefix ∙_) (assoc (append first) (cong B.K B.frame) B.N.simple)
    ∙ cong (λ p → S.prefix ∙ p ∙ B.N.simple) movement
    ∙ cong (S.prefix ∙_) (sym (assoc (cong K B.frame) (append last) B.N.simple))
    ∙ cong (λ p → S.prefix ∙ cong K B.frame ∙ p) ending
