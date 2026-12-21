{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicFillingChoices where

-- The raw cubic class is 112 times the coextension. Its triple
-- determines the sign, and translating by three-torsion does not
-- change that sign. All three oriented cubic roots occur.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import ElevenCubic using (A; D)
open import ElevenThreePrimary using (Root; x; module OnFive)
open import ElevenAttaching using (Null; inhabited; module With; module FromCubic)
open import ElevenResidue using (C; on-five; zero-five)
open import JamesFillingAction using (Loop; module Cubic)
open import JamesFillingImage using (module Third)
import ElevenChart as V
import CubicGenerator as G
open IsGroupHom

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd C)
  s = Torsion.scale A (π'-comm 14 {A = S₊∙ 5})
  triple = fst (s 3)
  b = G.bottom
  Signed : fst A → Type₀
  Signed v = (triple v ≡ b) ⊎ (triple v ≡ X.inv b)

  opaque
    distinct : ¬ (b ≡ X.inv b)
    distinct p = G.nontrivial (sym (X.·IdR b) ∙ cong (b X.·_)
      (sym (cong (b X.·_) (X.·IdR b ∙ p) ∙ X.·InvR b)) ∙ G.killed)

    determined : (r w : Root) → x r ≡ x w → r ≡ w
    determined r w p = Σ≡Prop (λ a t u → Σ≡Prop (λ _ → X.is-set _ _)
      (G.independent (a , t) (a , u))) (Σ≡Prop (λ _ → GroupStr.is-set (snd D) _ _) p)

  module Orient (o : V.Order A) where
    e : GroupEquiv (ℤGroup/ 9) V.Small.group
    e = V.Mark.chart 1 o OnFive.C.small
    t : fst V.Small.group
    t = b , multiply A b 3 3 ∙ cong triple G.killed ∙ rUnitℤ· A (pos 3)
    i = invEq (fst e) t

    opaque
      killed : Period 3 (ℤGroup/ 9) i
      killed = sym (retEq (fst e) (pos 3 ℤ[ ℤGroup/ 9 ]· i)) ∙ cong (invEq (fst e))
        (homPresℤ· (GroupEquiv→GroupHom e) i (pos 3)
         ∙ cong (pos 3 ℤ[ V.Small.group ]·_) (secEq (fst e) t)
         ∙ kerGroup≡ V.Small.scale G.killed ∙ sym (pres1 (snd e))) ∙ retEq (fst e) fzero

      cases : (j : Fin 9) → Period 3 (ℤGroup/ 9) j → fst (fst (fst e) j) ≡ b → Signed (fst o)
      cases (0 , _) p q = Empty.rec (G.nontrivial (sym q ∙ cong fst (pres1 (snd e))))
      cases (1 , _) p q = Empty.rec (snotz (cong fst p))
      cases (2 , _) p q = Empty.rec (snotz (cong fst p))
      cases (3 , _) p q = inl q
      cases (4 , _) p q = Empty.rec (snotz (cong fst p))
      cases (5 , _) p q = Empty.rec (snotz (cong fst p))
      cases (6 , _) p q = inr (cong fst (presinv (snd e) (6 , tt)) ∙ cong X.inv q)
      cases (7 , _) p q = Empty.rec (snotz (cong fst p))
      cases (8 , _) p q = Empty.rec (snotz (cong fst p))
      cases (9 , ())

    sign = cases i killed (cong fst (secEq (fst e) t))

  orient : (v : fst A) → Signed v → Root
  orient v (inl p) = G.from-triple v p
  orient v (inr p) = G.from-triple (X.inv v)
    (presinv (snd (s 3)) v ∙ cong X.inv p ∙ GroupTheory.invInv A b)

  opaque
    positive : (w : Root) (v : fst A) (d : Signed v) → v ≡ x w → orient v d ≡ w
    positive w v d@(inl _) m = determined (orient v d) w m
    positive w v (inr p) m = Empty.rec (distinct (sym (cong triple m ∙ G.relation w) ∙ p))

    negative : (w : Root) (v : fst A) (d : Signed v) → v ≡ X.inv (x w) → orient v d ≡ w
    negative w v (inl p) m = Empty.rec (distinct (sym p ∙ cong triple m
      ∙ presinv (snd (s 3)) (x w) ∙ cong X.inv (G.relation w)))
    negative w v d@(inr _) m = determined (orient v d) w
      (cong X.inv m ∙ GroupTheory.invInv A (x w))

raw : Null → fst A
raw p = fst (s 112) (With.x p)

private
  sign : (p : Null) → Signed (raw p)
  sign p = Orient.sign (FromCubic.order (With.x p) (With.spans p))

cubic : Null → Root
cubic p = orient (raw p) (sign p)

private
  module At (p : Null) where
    y = With.x p
    z = raw p

    opaque
      realize : (v : fst A) → triple v ≡ triple z →
        T.∥ Σ[ l ∈ Loop ] raw (Cubic.move p l) ≡ v ∥₁
      realize v h = T.map (λ { (l , e) → l , cong (fst (s 112)) e ∙ value })
        (transport (sym (Third.orbit p u)) unchanged)
        where
        a : fst A
        a = v X.· X.inv z
        u : fst A
        u = a X.· y
        small : Period 3 A a
        small = pres· (snd (s 3)) v (X.inv z)
          ∙ cong₂ X._·_ h (presinv (snd (s 3)) z) ∙ X.·InvR _
        unchanged : fst on-five u ≡ fst on-five y
        unchanged = pres· (snd on-five) a y ∙ cong (Y._· fst on-five y)
          (zero-five a (multiply A a 28 3 ∙ cong (pos 28 ℤ[ A ]·_) small ∙ rUnitℤ· A _))
          ∙ Y.·IdL _
        value : fst (s 112) u ≡ v
        value = pres· (snd (s 112)) a y ∙ cong (X._· z)
          (sym (X.·IdR _) ∙ snd (inverse 3 112 1 37 refl) A a small)
          ∙ sym (X.·Assoc v (X.inv z) z) ∙ cong (v X.·_) (X.·InvL z) ∙ X.·IdR _

      adjust : (w : Root) → Signed z →
        T.∥ Σ[ l ∈ Loop ] cubic (Cubic.move p l) ≡ w ∥₁
      adjust w (inl h) = T.map (λ { (l , e) → l , positive w (raw (Cubic.move p l))
        (sign (Cubic.move p l)) e }) (realize (x w) (G.relation w ∙ sym h))
      adjust w (inr h) = T.map (λ { (l , e) → l , negative w (raw (Cubic.move p l))
        (sign (Cubic.move p l)) e }) (realize (X.inv (x w))
          (presinv (snd (s 3)) (x w) ∙ cong X.inv (G.relation w) ∙ sym h))

opaque
  varies : (p : Null) (w : Root) → T.∥ Σ[ l ∈ Loop ] cubic (Cubic.move p l) ≡ w ∥₁
  varies p w = At.adjust p w (sign p)

  onto : (w : Root) → T.∥ Σ[ p ∈ Null ] cubic p ≡ w ∥₁
  onto w = T.rec T.squash₁ (λ p → T.map
    (λ { (l , t) → Cubic.move p l , t }) (varies p w)) inhabited
