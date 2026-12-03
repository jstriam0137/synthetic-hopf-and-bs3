{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.CochainProjectionComplex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.CochainFixedGroup as G

module At (C : HC.ShortComplex ℓ-zero) (p : HC.ChainMap C C)
  (ii : ∀ x → HC.ChainMap.onIncoming p .fst (HC.ChainMap.onIncoming p .fst x) ≡ HC.ChainMap.onIncoming p .fst x)
  (im : ∀ x → HC.ChainMap.onMiddle p .fst (HC.ChainMap.onMiddle p .fst x) ≡ HC.ChainMap.onMiddle p .fst x)
  (io : ∀ x → HC.ChainMap.onOutgoing p .fst (HC.ChainMap.onOutgoing p .fst x) ≡ HC.ChainMap.onOutgoing p .fst x) where
  module D = HC.ShortComplex C
  module P = HC.ChainMap p
  module I = G.Fixed {G = D.Incoming} P.onIncoming
  module M = G.Fixed {G = D.Middle} P.onMiddle
  module O = G.Fixed {G = D.Outgoing} P.onOutgoing

  sub : HC.ShortComplex ℓ-zero
  sub .HC.ShortComplex.Incoming = I.group
  sub .HC.ShortComplex.Middle = M.group
  sub .HC.ShortComplex.Outgoing = O.group
  sub .HC.ShortComplex.incoming .fst (x , h) = D.incoming .fst x , P.incoming-square x ∙ cong (D.incoming .fst) h
  sub .HC.ShortComplex.incoming .snd = makeIsGroupHom (λ x y → M.same (IsGroupHom.pres· (D.incoming .snd) (x .fst) (y .fst)))
  sub .HC.ShortComplex.outgoing .fst (x , h) = D.outgoing .fst x , P.outgoing-square x ∙ cong (D.outgoing .fst) h
  sub .HC.ShortComplex.outgoing .snd = makeIsGroupHom (λ x y → O.same (IsGroupHom.pres· (D.outgoing .snd) (x .fst) (y .fst)))
  sub .HC.ShortComplex.square-zero x = O.same (D.square-zero (x .fst))

  include : HC.ChainMap sub C
  include .HC.ChainMap.onIncoming = I.incl
  include .HC.ChainMap.onMiddle = M.incl
  include .HC.ChainMap.onOutgoing = O.incl
  include .HC.ChainMap.incoming-square x = refl
  include .HC.ChainMap.outgoing-square x = refl
  project : HC.ChainMap C sub
  project .HC.ChainMap.onIncoming = I.project ii
  project .HC.ChainMap.onMiddle = M.project im
  project .HC.ChainMap.onOutgoing = O.project io
  project .HC.ChainMap.incoming-square x = M.same (P.incoming-square x)
  project .HC.ChainMap.outgoing-square x = O.same (P.outgoing-square x)

