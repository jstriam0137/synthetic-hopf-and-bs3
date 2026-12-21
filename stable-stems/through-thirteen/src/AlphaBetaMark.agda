{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaMark where

-- Fix the sign of α₁(3) by its double suspension. The ambiguity of
-- β₁(5) consists of triples in the cyclic nine-torsion group, hence
-- disappears on composition. No choice of a Toda system is made.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThirdEndpoints using (module Axis)
open import TenthSuspensions using (A)
open import TenthDescent using (E₅)
open import AlphaBetaThree using (G; H; α; order)
import AlphaBetaThree as Lower
import StemSeven.EtaPre as Pre
import ThirdSquare as Mark
import BetaOne as B
import BetaFive as Five
import BetaTriple
import TenthComplete as Ten
import NinthTorsion as N
open ST using (∣_∣₂)
open IsGroupHom

after : fst G → GroupHom (A 5) H
after = ST.rec isSetGroupHom λ a → compGroupHom E₅ (π'∘∙Hom 15 a)
read = after Mark.x

private
  module X = GroupStr (snd (A 5))
  module V = GroupStr (snd H)
  module P = GroupTheory H
  module D = Axis 0
  module Three = Torsion (A 5) (π'-comm 13 {A = S₊∙ 5}) 3
  pre = λ (u : S₊∙ 15 →∙ S₊∙ 5) → Pre.With.At.by u (S₊∙ 3)

  abstract
    multiple : Σ[ n ∈ ℕ ] pos n ℤ[ G ]· Mark.x ≡ α
    multiple = fst r , isInjective→isMono double injective
      (homPresℤ· double Mark.x (pos (fst r))
        ∙ cong (pos (fst r) ℤ[ D.G ]·_) Mark.raised ∙ snd r)
      where
      r : Σ[ n ∈ ℕ ] pos n ℤ[ D.G ]· ∣ B.α₁ 0 ∣₂ ≡ fst double α
      r = D.multiple _ _ (B.three 0 , B.nonzero 0)
        (sym (homPresℤ· double α (pos 3)) ∙ cong (fst double) order ∙ pres1 (snd double))

    evaluate : (u : S₊∙ 15 →∙ S₊∙ 5) (a : fst G) → fst (after a) ∣ u ∣₂ ≡ fst (pre u) a
    evaluate u = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    live : (u : S₊∙ 15 →∙ S₊∙ 5) → Five.Member ∣ u ∣₂ → ¬ (fst read ∣ u ∣₂ ≡ V.1g)
    live u m z = Lower.At.nonzero u m (cong (fst (pre u)) (sym (snd multiple))
      ∙ homPresℤ· (pre u) Mark.x (pos (fst multiple))
      ∙ cong (pos (fst multiple) ℤ[ H ]·_) (sym (evaluate u Mark.x) ∙ z)
      ∙ rUnitℤ· H (pos (fst multiple)))

    triples : (v : fst (A 5)) → pos 3 ℤ[ H ]· fst read v ≡ V.1g
    triples = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (pos 3 ℤ[ H ]·_) (evaluate u Mark.x)
      ∙ sym (homPresℤ· (pre u) Mark.x (pos 3))
      ∙ cong (fst (pre u)) Mark.period ∙ pres1 (snd (pre u))

    divides : (c : Five.Candidate) (x : fst (A 5)) → pos 3 ℤ[ A 5 ]· x ≡ X.1g →
      Σ[ v ∈ fst (A 5) ] pos 3 ℤ[ A 5 ]· v ≡ x
    divides (v , m) x z = fst (fst r) , sym (homPresℤ· N.forget (fst r) (pos 3)) ∙ cong fst (snd r)
      where
      module C = Chart 8 N.B (Ten.Lower.At.chart v m)
      u : fst N.B
      u = x , multiply (A 5) x 3 3 ∙ cong (pos 3 ℤ[ A 5 ]·_) z ∙ rUnitℤ· (A 5) (pos 3)
      r : Σ[ t ∈ fst N.B ] pos 3 ℤ[ N.B ]· t ≡ u
      r = C.divide 2 3 refl u (kerGroup≡ N.Nine.scale (homPresℤ· N.forget u (pos 3) ∙ z))

  value : Five.Candidate → fst H
  value c = fst read (fst c)

  abstract
    same : (c d : Five.Candidate) → value c ≡ value d
    same c d = P.·CancelR (V.inv (value d))
      (sym (cong (value c V.·_) (presinv (snd read) (fst d)))
        ∙ sym (pres· (snd read) (fst c) (X.inv (fst d)))
        ∙ cong (fst read) (sym (snd r)) ∙ homPresℤ· read (fst r) (pos 3)
        ∙ triples (fst r) ∙ sym (V.·InvR (value d)))
      where
      t : fst (A 5)
      t = fst c X.· X.inv (fst d)
      z : pos 3 ℤ[ A 5 ]· t ≡ X.1g
      z = pres· (snd Three.scale) (fst c) (X.inv (fst d))
        ∙ cong₂ X._·_ (BetaTriple.independent c d) (presinv (snd Three.scale) (fst d))
        ∙ X.·InvR _
      r : Σ[ v ∈ fst (A 5) ] pos 3 ℤ[ A 5 ]· v ≡ t
      r = divides c t z

  descend : T.∥ Five.Candidate ∥₁ → fst H
  descend = T.rec→Set V.is-set value same

product : fst H
product = descend Five.exists

abstract
  marked : (x : fst (A 5)) → Five.Member x → product ≡ fst read x
  marked x m = cong descend (T.squash₁ Five.exists T.∣ x , m ∣₁)

  three : pos 3 ℤ[ H ]· product ≡ 1π' 16
  three = T.rec (V.is-set _ _) (λ { (x , m) →
    cong (pos 3 ℤ[ H ]·_) (marked x m) ∙ triples x }) Five.exists

  nonzero : ¬ (product ≡ 1π' 16)
  nonzero z = T.rec Empty.isProp⊥ (λ { (x , m) → test x m }) Five.exists
    where
    test : (x : fst (A 5)) → Five.Member x → Empty.⊥
    test = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Empty.isProp⊥))
      λ u m → live u m (sym (marked ∣ u ∣₂ m) ∙ z)
