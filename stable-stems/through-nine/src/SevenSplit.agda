{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenSplit where

-- A cyclic detector of even order. Any nonzero value killed by
-- two is the same half-period, constructively, in any chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; ·-comm) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
import StableStems.TwoValues as Two

module Half (N m : ℕ) (factor : 2 * m ≡ suc N)
  (W : Group₀) (e : GroupEquiv (ℤGroup/ suc N) W) where
  private
    module P = Chart N W e
    module W = GroupStr (snd W)
    t = pos m ℤ[ W ]· P.generator
    twice : pos 2 ℤ[ W ]· t ≡ W.1g
    twice = sym (multiply W P.generator 2 m)
      ∙ cong (λ n → pos n ℤ[ W ]· P.generator) factor ∙ P.period P.generator
    module V = Two.Pair W t twice

  abstract
    values : (x : fst W) → pos 2 ℤ[ W ]· x ≡ W.1g → V.Either x
    values x p = let y , q = P.divide 1 m factor x p
                     k = fst (invEq (fst e) y)
      in subst V.Either (sym (multiply W P.generator k m)
        ∙ cong (λ n → pos n ℤ[ W ]· P.generator) (·-comm k m)
        ∙ multiply W P.generator m k ∙ cong (pos m ℤ[ W ]·_) (P.generates y) ∙ q)
        (V.times k)

    unique : (w : fst W) → pos 2 ℤ[ W ]· w ≡ W.1g → (w ≡ W.1g → Empty.⊥) →
      (x : fst W) → pos 2 ℤ[ W ]· x ≡ W.1g → (x ≡ W.1g) ⊎ (x ≡ w)
    unique w p nz x q with values x q | values w p
    ... | inl r | _ = inl r
    ... | inr r | inl s = Empty.rec (nz s)
    ... | inr r | inr s = inr (r ∙ sym s)

C₂ = ℤGroup/ 2
private
  module C = GroupStr (snd C₂)
  open IsGroupHom

-- The map being certified depends only on the inclusion and lift.
-- Thus even a merely existing detector suffices for the splitting.
module Extend (G B : Group₀) (i : GroupHom G B)
  (comm : (x y : fst B) → GroupStr._·_ (snd B) x y ≡ GroupStr._·_ (snd B) y x)
  (a : fst B) (aa : pos 2 ℤ[ B ]· a ≡ GroupStr.1g (snd B)) where
  private
    module G = GroupStr (snd G)
    open GroupStr (snd B)
    read : fst C₂ → fst B
    read (zero , _) = 1g
    read (suc _ , _) = a

    send : GroupHom C₂ B
    fst send = read
    snd send = makeIsGroupHom λ
      { (zero , _) b → cong read (C.·IdL b) ∙ sym (·IdL (read b))
      ; b (zero , _) → cong read (C.·IdR b) ∙ sym (·IdR (read b))
      ; (1 , _) (1 , _) → sym (Two.Pair.square B a aa)
      ; (suc (suc _) , p) _ → Empty.rec p
      ; _ (suc (suc _) , p) → Empty.rec p }

    interchange : (u v w z : fst B) → (u · w) · (v · z) ≡ (u · v) · (w · z)
    interchange u v w z = sym (·Assoc u w (v · z))
      ∙ cong (u ·_) (·Assoc w v z ∙ cong (_· z) (comm w v) ∙ sym (·Assoc v w z))
      ∙ ·Assoc u v (w · z)

  hom : GroupHom (DirProd G C₂) B
  fst hom (x , b) = fst i x · read b
  snd hom = makeIsGroupHom λ { (x , b) (y , c) →
    cong₂ _·_ (pres· (snd i) x y) (pres· (snd send) b c)
    ∙ interchange (fst i x) (read b) (fst i y) (read c) }

  first : (x : fst G) → fst hom (x , C.1g) ≡ fst i x
  first x = ·IdR _

  last : fst hom (G.1g , (1 , tt)) ≡ a
  last = cong (_· a) (pres1 (snd i)) ∙ ·IdL _

  module Detect (inj : isInjective i) (W : Group₀) (H : GroupHom B W)
    (annihilate : (x : fst G) → isInKer H (fst i x))
    (exact : (x : fst B) → isInKer H x → isInIm i x)
    (nz : isInKer H a → Empty.⊥)
    (values : (x : fst B) → isInKer H x ⊎ (fst H x ≡ fst H a)) where
    private
      module D = GroupStr (snd W)
      abstract
        mono : isInjective hom
        mono (x , b) = ℤ/2-elim {A = λ c → isInKer hom (x , c) → (x , c) ≡ (G.1g , C.1g)}
          (λ p → ≡-× (inj x (sym (first x) ∙ p)) refl)
          (λ p → Empty.rec (nz (sym (D.·IdL _) ∙ cong (D._· fst H a) (sym (annihilate x))
            ∙ sym (pres· (snd H) (fst i x) a) ∙ cong (fst H) p ∙ pres1 (snd H)))) b

        onto : isSurjective hom
        onto y with values y
        ... | inl p = T.map (λ { (x , q) → (x , C.1g) , first x ∙ q }) (exact y p)
        ... | inr p = T.map (λ { (x , q) → (x , (1 , tt)) ,
          cong (_· a) q ∙ sym (·Assoc y (inv a) a) ∙ cong (y ·_) (·InvL a) ∙ ·IdR y })
          (exact (y · inv a) (pres· (snd H) y (inv a)
            ∙ cong₂ D._·_ p (presinv (snd H) a) ∙ D.·InvR _))

    complete : isEquiv (fst hom)
    complete = snd (fst (BijectionIsoToGroupEquiv (bijIso hom mono onto)))
