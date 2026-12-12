{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Synthesis where

-- Given the eight-divisibility detector, it suffices to bound the
-- entire group. No bound for a particular image is necessary.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
import StemSeven.Divisibility as Div
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemSeven.Client public using (G; K; D₇; Projection; SphereFibre; Stem; StableStem; FibreCalculation;
  bridge; stabilize; comparison-path; AtOne; OddTests)
open import StemSeven.Reduction using (module GG)
open import StemSeven.PrimePieces public using (Odd)
import StemSeven.PrimePieces as Pieces
import StemSeven.Parity as P
import StemSeven.Client as Client
import StemSeven.Stable as Stable
import StemSeven.Assemble as Assemble
import StemSeven.LowerBound as Lower
import StemSeven.Index240 as Index

Size = Bound 240 (fst G)
module SS = GroupStr (snd K)

abstract
  size : Stem → Size
  size e n a = T.∣ (λ i → invEq (fst e) (a i)) ,
    (λ i j p → sym (secEq (fst e) (a i)) ∙ cong (fst (fst e)) p ∙ secEq (fst e) (a j)) ∣₁

module On (h : Projection) (s : SphereFibre h) where
  private
    module C = Client.On h s
    module R = Assemble.On h s
  open R public using (x; Test)
  Detect = (n : ℕ) → pos n ℤ[ G ]· x ≡ GG.1g → n mod 8 ≡ 0
  Remaining = Size × T.∥ Odd ∥₁ × Test

  abstract
    necessary : Stem → Remaining
    necessary e = size e , T.∣ R.odd e ∣₁ , R.two e

  module With (detect : Detect) where
    abstract
      stable-divides : (n : ℕ) → pos n ℤ[ K ]· stabilize h ≡ SS.1g → n mod 8 ≡ 0
      stable-divides n p = detect n (sym (retEq (fst bridge) _)
        ∙ cong (invEq (fst bridge)) (homPresℤ· (GroupEquiv→GroupHom bridge) x (pos n)
          ∙ cong (pos n ℤ[ K ]·_) (comparison-path h) ∙ p ∙ sym (IsGroupHom.pres1 (snd bridge)))
        ∙ retEq (fst bridge) GG.1g)

      sixty : ¬ pos 60 ℤ[ K ]· stabilize h ≡ SS.1g
      sixty p = snotz (stable-divides 60 p)

    -- The first eight multiples are distinct even in the absence of
    -- an upper bound or an odd-primary witness.
    private
      module D = Div.On K (stabilize h)
      apart : D.Apart 7
      apart (i , u) p = snotz
        (sym (<→mod≡id (suc i) 8 (<ᵗ→< {n = suc i} {m = 8} u)) ∙ stable-divides (suc i) p)
      enum : Fin 8 → fst K
      enum i = D.multiple (fst i)
      separate : {i j : Fin 8} → enum i ≡ enum j → i ≡ j
      separate {i} {j} p = toℕ-injective {k = 8} (D.distinct 7 apart i j p)

    first-eight : Fin 8 ↪ fst K
    first-eight = enum , injEmbedding SS.is-set separate

    module Given (o : Odd) where
      private
        module Y = Pieces.Given o
        period : pos 15 ℤ[ G ]· Y.c ≡ GG.1g
        period = sym (homPresℤ· P.double Y.b (pos 15)) ∙ cong (fst P.double) Y.period
          ∙ IsGroupHom.pres1 (snd P.double)
        three : ¬ pos 5 ℤ[ G ]· Y.c ≡ GG.1g
        three p = Y.by-three (C.mono _ (homPresℤ· P.double Y.b (pos 5) ∙ p))
        five : ¬ pos 3 ℤ[ G ]· Y.c ≡ GG.1g
        five p = Y.by-five (C.mono _ (homPresℤ· P.double Y.b (pos 3) ∙ p))

      module Small = Lower.On G x detect Y.c period three five
      lower : Fin 120 ↪ fst G
      lower = Small.embedding

      module Bounded (bd : Size) where
        module I = Index.On G x detect Y.c period three five bd
        annihilated : pos 240 ℤ[ G ]· x ≡ GG.1g
        annihilated = I.period
        module Finish (test : Test) where
          open I.Cyclic (π'-comm 14 {A = S₊∙ 9}) test public using (generator; equivalence; at-one)
          stable : StableStem
          stable = Stable.to-spectrum equivalence
          fibre : FibreCalculation
          fibre = C.to-fibre equivalence

    abstract
      sufficient : Remaining → T.∥ StableStem ∥₁
      sufficient (bd , o , t) = T.map (λ a → Given.Bounded.Finish.stable a bd t) o

      iff : T.∥ StableStem ∥₁ ≃ Remaining
      iff = propBiimpl→Equiv T.squash₁ (isProp× (isPropBound 240 _) (isProp× T.squash₁ (isProp¬ _)))
        (T.rec (isProp× (isPropBound 240 _) (isProp× T.squash₁ (isProp¬ _)))
          (λ e → necessary (Stable.from-spectrum e))) sufficient

      specified : Remaining → OddTests K (stabilize h) → AtOne K (stabilize h)
      specified r = C.stable-generator (sufficient r)
