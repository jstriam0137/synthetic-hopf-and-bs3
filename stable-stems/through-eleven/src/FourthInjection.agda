{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthInjection where

-- The boundary π₁₆(S⁹) → π₁₄(F) is cyclic. Its image contains the
-- relation with quaternionic coordinate 2σ′. Compare the lower
-- coordinate modulo four using the two successive James fibres.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (fourteen-seven)
open import MarkedSeventh using (seventh-stem)
open import SevenFibreHopf using (module Adj)
open import FiveFibre using (James; Agreement)
open import FourthIntersection using (Div)
open import QuaternionicImage using (B; D; G; F; E₃; E₄; desuspend)
import FiveJames
import UnstableQuaternion as Split
import FourthFibre
import FourthIntersection

open IsGroupHom
private
  module A = Split.Given q chart 12
  module U = GroupStr (snd B)
  module Y = GroupStr (snd D)
  module Z = GroupStr (snd F)
  module C = Chart 119 B fourteen-seven
  module V = Chart 239 (π'Gr 15 (S₊∙ 9)) (seventh-stem 0)
  σ = pos 2 ℤ[ B ]· C.generator
  e = fst A.splitting
  top : GroupHom G B
  top = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv A.splitting))
    (fst , makeIsGroupHom (λ _ _ → refl))
  bottom : GroupHom G D
  bottom = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv A.splitting))
    (snd , makeIsGroupHom (λ _ _ → refl))

  abstract
    tail : (d : fst D) → invEq e (fst E₃ d) ≡ (U.1g , d)
    tail d = cong (invEq e) (sym (A.formula U.1g d
      ∙ cong (λ x → GroupStr._·_ (snd G) x (fst E₃ d)) (pres1 (snd A.post))
      ∙ GroupStr.·IdL (snd G) _)) ∙ retEq e _

    relation : T.∥ Σ[ z ∈ fst G ] (fst top z ≡ σ) × isInKer E₄ z ∥₁
    relation = T.map (λ { (d , p) → fst e (σ , Y.inv d) , cong fst (retEq e _) ,
      cong (fst E₄) (A.formula σ (Y.inv d)) ∙ pres· (snd E₄) _ _
        ∙ cong (fst E₄ (fst A.post σ) Z.·_) (presinv (snd (compGroupHom E₃ E₄)) d
          ∙ cong Z.inv p) ∙ Z.·InvR _ }) (desuspend C.generator)

  module Test (h : James) (p : Agreement h) where
    module J = FourthFibre.On h p
    module S = Adj (S₊∙ 8) 14
    X = π'Gr 13 J.F.fib
    i = J.include
    b = compGroupHom S.down (J.F.B→fib 13)
    g = fst b V.generator
    project = J.G.fib→A 13

    abstract
      deep : (u : fst G) → isInKer i u → Div G 8 u
      deep u r = T.rec T.squash₁ (λ { (a , t) →
        T.rec T.squash₁ (λ { (a₁ , t₁) →
          T.rec T.squash₁ (λ { (a₂ , t₂) →
            T.map (λ { (a₃ , t₃) → fst project a₃ ,
              sym (homPresℤ· project a₃ (pos 8))
              ∙ cong (fst project) (multiply J.B a₃ 4 2 ∙ cong (pos 4 ℤ[ J.B ]·_) t₃
                ∙ multiply J.B a₂ 2 2 ∙ cong (pos 2 ℤ[ J.B ]·_) t₂ ∙ t₁) ∙ t })
              (J.halves a₂) }) (J.halves a₁) }) (J.halves a) })
              (J.G.Ker-A→B⊂Im-fib→A 13 u r)

      period : pos 240 ℤ[ X ]· g ≡ GroupStr.1g (snd X)
      period = sym (homPresℤ· b V.generator (pos 240))
        ∙ cong (fst b) (V.period V.generator) ∙ pres1 (snd b)

      covers : (u : fst G) → isInKer E₄ u →
        T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ X ]· g ≡ fst i u ∥₁
      covers u k = T.map (λ { (a , t) → fst (invEq (fst (seventh-stem 0)) (fst S.up a)) ,
        sym (homPresℤ· b V.generator (pos (fst (invEq (fst (seventh-stem 0)) (fst S.up a))))) ∙ cong (fst b) (V.generates (fst S.up a))
          ∙ cong (fst (J.F.B→fib 13)) (Iso.ret (fst S.adj) a) ∙ t }) (J.boundary u k)

      detect : (x : fst D) → pos 2 ℤ[ D ]· x ≡ Y.1g →
        isInKer E₄ (fst E₃ x) → Div D 4 x
      detect x two k = T.rec T.squash₁ (λ { (z , a , r) → T.rec2 T.squash₁
        (λ { (n , t) (m , v) → subst (Div D 4) (cong snd (tail x))
          (FourthIntersection.With.intersection (π'-comm 11 {A = S₊∙ 3}) fourteen-seven
            top bottom i deep z a (fst E₃ x) (cong fst (tail x))
            (sym (homPresℤ· E₃ x (pos 2)) ∙ cong (fst E₃) two ∙ pres1 (snd E₃))
            g period n m t v) }) (covers _ k) (covers z r) }) relation

abstract
  divisible : (x : fst D) → pos 2 ℤ[ D ]· x ≡ Y.1g →
    isInKer E₄ (fst E₃ x) → Div D 4 x
  divisible x t r = T.rec T.squash₁ (λ { (h , p) → Test.detect h p x t r }) FiveJames.extension
