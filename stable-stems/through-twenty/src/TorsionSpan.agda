{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorsionSpan where

-- A pair of surjections with the same kernel identifies the two
-- quotients. For a span of mod-p comparisons it is enough to check
-- one kernel inclusion, if one end has no elements of order p².
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
open import MultipleLift using (Divides)
open import PrimeTransfer using (Reduced)
open IsGroupHom

module Quotients {X A B : Group₀} (f : GroupHom X A) (g : GroupHom X B)
  (u : isSurjective f) (v : isSurjective g)
  (r : (x : fst X) → isInKer f x → isInKer g x)
  (s : (x : fst X) → isInKer g x → isInKer f x) where
  private
    module X = GroupStr (snd X)
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    Fibre : fst A → Type₀
    Fibre y = Σ[ x ∈ fst X ] fst f x ≡ y

    abstract
      same : (y : fst A) (a b : Fibre y) → fst g (fst a) ≡ fst g (fst b)
      same y (a , p) (b , q) =
        sym (B.·IdR _) ∙ cong (fst g a B.·_) (sym (B.·InvL _))
        ∙ B.·Assoc _ _ _ ∙ cong (B._· fst g b)
          (cong (fst g a B.·_) (sym (presinv (snd g) _))
          ∙ sym (pres· (snd g) a (X.inv b))
          ∙ r _ (pres· (snd f) a (X.inv b)
            ∙ cong₂ A._·_ p (presinv (snd f) b ∙ cong A.inv q) ∙ A.·InvR _))
        ∙ B.·IdL _

    read : fst A → fst B
    read x = T.rec→Set B.is-set {A = Fibre x} (λ h → fst g (fst h)) (same x) (u x)

  abstract
    computes : (x : fst X) → read (fst f x) ≡ fst g x
    computes x = cong (T.rec→Set B.is-set {A = Fibre (fst f x)} (λ h → fst g (fst h)) (same _))
      (T.squash₁ (u _) T.∣ x , refl ∣₁)

    hom : IsGroupHom (snd A) read (snd B)
    hom = makeIsGroupHom λ a b → T.rec2 (B.is-set _ _)
      (λ { (x , p) (y , q) →
        cong read (sym (pres· (snd f) x y ∙ cong₂ A._·_ p q)) ∙ computes _
        ∙ pres· (snd g) x y ∙ cong₂ B._·_ (sym (cong read (sym p) ∙ computes x))
          (sym (cong read (sym q) ∙ computes y)) }) (u a) (u b)

    inject : isInjective (read , hom)
    inject a p = T.rec (A.is-set _ _) (λ { (x , q) → sym q
      ∙ s x (sym (computes x) ∙ cong read q ∙ p) }) (u a)

    onto : isSurjective (read , hom)
    onto b = T.map (λ { (x , p) → fst f x , computes x ∙ p }) (v b)

  chart : GroupEquiv A B
  chart = BijectionIsoToGroupEquiv (bijIso (read , hom) inject onto)

module Compare (p : ℕ) {X A B : Group₀} (cx : Comm X) (ca : Comm A) (cb : Comm B)
  (f : GroupHom X A) (g : GroupHom X B) (u : Divides p f) (v : Divides p g)
  (red : Reduced p A) (detect : (x : fst X) → pos p ℤ[ X ]· x ≡ GroupStr.1g (snd X) →
    isInKer f x → isInKer g x) where
  module U = Torsion X cx p
  module V = Torsion A ca p
  module W = Torsion B cb p
  a = At.restriction cx ca f p
  b = At.restriction cx cb g p
  private
    module X = GroupStr (snd X)
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    abstract
      left : isSurjective a
      left (y , q) = T.map (λ { (x , r , s) → (x , r) , kerGroup≡ V.scale s })
        (u _ y (q ∙ sym (pres1 (snd f))))

      right : isSurjective b
      right (y , q) = T.map (λ { (x , r , s) → (x , r) , kerGroup≡ W.scale s })
        (v _ y (q ∙ sym (pres1 (snd g))))

      to : (x : fst U.group) → isInKer a x → isInKer b x
      to (x , t) r = kerGroup≡ W.scale (detect x t (cong fst r))

      from : (x : fst U.group) → isInKer b x → isInKer a x
      from (x , t) r = kerGroup≡ V.scale (T.rec (A.is-set _ _) (λ { (y , q , _) →
        let l = sym (homPresℤ· f y (pos p)) ∙ cong (fst f) q in
        sym l ∙ red (fst f y) (cong (fst V.scale) l ∙ snd (fst a (x , t))) })
        (v x B.1g (pres1 (snd W.scale) ∙ sym (cong fst r))))

  open Quotients a b left right to from public using (chart; computes)

  abstract
    target : Reduced p B
    target y r = T.rec (B.is-set _ _) (λ { (x , q , e) →
      sym e ∙ detect x q (T.rec (A.is-set _ _) (λ { (z , s , _) →
        let l = sym (homPresℤ· f z (pos p)) ∙ cong (fst f) s in
        sym l ∙ red (fst f z) (cong (fst V.scale) l ∙ snd (fst a (x , q))) })
        (v x y (sym e))) }) (v X.1g (fst W.scale y) (r ∙ sym (pres1 (snd g))))
