{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterIndex where

-- The exceptional comparison is sharp. The James invariant on
-- π₂₄(S⁹) takes precisely the values 0 and 120σ₁₇.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (snotz)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem)
open import EightLetterPassage using (James; Agreement)
open import EightLetterFibre using (X)
open import EightLetterKernel using (P)
open import EighthSuspension using (Z; U; next)
import LoopHopf
import EightLetterFibre
import EightLetterPassage
import FourteenOctonionKernel as O
import NineKernel
import CyclicColumnKernel
open IsGroupHom

B₉ = π'Gr 23 (S₊∙ 9)
private
  module L = LoopHopf.Between X (S₊∙ 16)
  module C = Chart 239 Z (seventh-stem 8)
half = pos 120 ℤ[ Z ]· C.generator

module At (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p using (module F; module G; j; include; onto)
  module B = EightLetterPassage.Over h p
  module Low = L.With h j (λ _ → refl) 21
  module High = L.Degree h j (λ _ → refl) 22 (snd (fst B.bridge))
  H = L.H h 22
  open High public using (exact)
  open L.With h j (λ _ → refl) 22 public using (annihilate)
  private
    module N = NineKernel.James.Degree 6 20
    D = π'Gr 21 F.fib
    δ = compGroupHom (L.Target.down 22) (F.B→fib 21)
    W = compGroupHom P include
    module Compare = CyclicColumnKernel.At (π'-comm 20 {A = F.fib}) 239
      (seventh-stem 6) (seventh-stem 8) W δ

    abstract
      point : isInIm δ Compare.point
      point = T.map (λ { (v , t) → fst (L.Target.up 22) v ,
          cong (fst (F.B→fib 21)) (Iso.ret (fst (L.Target.adj 22)) v) ∙ t })
        (F.Ker-fib→A⊂Im-B→fib 21 _ (Low.lower (fst P Compare.X.generator)
          ∙ cong (fst (L.Source.down 21)) (N.killed Compare.X.generator)
          ∙ pres1 (snd (L.Source.down 21))))

      small : (v : fst U) → isInKer W v → Period 2 U v
      small v t = O.reflects v (cong (fst O.project) (B.preserve v t) ∙ pres1 (snd O.project))

      killed : (x : fst B₉) → isInKer δ (fst H x)
      killed x = F.Im-A→B⊂Ker-B→fib 21 _
        T.∣ fst (L.Source.down 22) x , sym (Iso.ret (fst (L.Target.adj 22)) _) ∣₁

      preimage : (x : fst Z) → isInIm W (fst δ x)
      preimage x = T.rec T.squash₁ (λ { (v , q) → T.map
        (λ { (u , t) → u , t ∙ q }) (B.Low.preimage v (Low.square v
          ∙ cong (fst (L.Source.up 21)) (cong (fst (F.fib→A 21)) q
            ∙ F.Im-B→fib⊂Ker-fib→A 21 _ T.∣ fst (L.Target.down 22) x , refl ∣₁)
          ∙ pres1 (snd (L.Source.up 21)))) }) (onto (fst δ x))

      zero : isInKer δ half
      zero = homPresℤ· δ C.generator (pos 120) ∙ T.rec (S.squash₂ _ _) (λ { (u , q) →
        cong (pos 120 ℤ[ D ]·_) (sym q) ∙ send {n = 120} include _ (O.all u) }) (preimage C.generator)

  abstract
    period : (x : fst B₉) → Period 2 Z (fst H x)
    period x = Compare.bounded 2 small point _ (killed x)

    hit : isInIm H half
    hit = T.map (λ { (v , t) → fst (L.Source.up 22) v ,
      cong (fst (L.Target.up 22)) (cong (fst (F.A→B 22))
        (Iso.ret (fst (L.Source.adj 22)) v) ∙ t) ∙ Iso.sec (fst (L.Target.adj 22)) half })
      (F.Ker-B→fib⊂Im-A→B 21 _ zero)

    nonzero : ¬ ((x : fst B₉) → isInKer H x)
    nonzero h = T.rec Empty.isProp⊥ (λ { (x , q) → snotz (C.detect 120 (sym q ∙ h x)) }) hit

    twice : (x : fst B₉) → isInIm next (pos 2 ℤ[ B₉ ]· x)
    twice x = exact _ (homPresℤ· H x (pos 2) ∙ period x)
