{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CalibratedCharacter where

-- Extend a binary character across a relation space.  The marked
-- choices of corrections need only agree up to the kernel of the
-- original character.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; idGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import BinaryFrames using (Two)
import ProbeDecoder
open IsGroupHom
private module B = AbGroupStr (snd Scalars)

module Over {X V D : AbGroup ℓ-zero}
  (f : AbGroupHom X V) (g : AbGroupHom X Scalars) (δ : AbGroupHom V D)
  (two : Two V) where
  private
    module A = AbGroupStr (snd X)
    module M = AbGroupStr (snd V)
    module N = AbGroupStr (snd D)
    module S = ProbeDecoder.At V two using (line; scale)

  Zero : fst V → Type
  Zero v = T.∥ Σ[ x ∈ fst X ] (fst f x ≡ v) × (fst g x ≡ false) ∥₁

  abstract
    base : Zero M.0g
    base = T.∣ A.0g , pres1 (snd f) , pres1 (snd g) ∣₁

    plus : (v w : fst V) → Zero v → Zero w → Zero (v M.+ w)
    plus v w = T.map2 λ { (x , p , q) (y , r , s) →
      x A.+ y , pres· (snd f) x y ∙ cong₂ M._+_ p r , pres· (snd g) x y ∙ cong₂ B._+_ q s }

  record Correction (d : AbGroupHom D D) : Type₁ where
    field
      Family : Type
      exists : T.∥ Family ∥₁
      lift : Family → AbGroupHom D V
      reads : (u : Family) (v : fst D) → fst δ (fst (lift u) v) ≡ fst d v
      difference : (u v : Family) (x : fst D) → Zero (fst (lift u) x M.+ fst (lift v) x)

  module Extend {d : AbGroupHom D D} (p : Correction d)
    (base-zero : (x : fst X) → isInKer f x → isInKer g x)
    (covers : (v : fst V) → isInKer δ v → isInIm f v)
    (lands : (x : fst X) → isInKer δ (fst f x))
    (splits : (v : fst V) → fst d (fst δ v) ≡ fst δ v) where
    open Correction p
    private
      adjust : Family → AbGroupHom V V
      adjust u = addGroupHom V V idGroupHom (compGroupHom δ (lift u))

      abstract
        vanishes : (u : Family) (v : fst V) → isInKer δ (fst (adjust u) v)
        vanishes u v = pres· (snd δ) v (fst (lift u) (fst δ v))
          ∙ cong (fst δ v N.+_) (reads u (fst δ v) ∙ splits v)
          ∙ sym (pres· (snd δ) v v) ∙ cong (fst δ) (two v) ∙ pres1 (snd δ)

      Reading : fst V → Type
      Reading v = Σ[ u ∈ Family ] Σ[ x ∈ fst X ] fst f x ≡ fst (adjust u) v
      possible : (v : fst V) → T.∥ Reading v ∥₁
      possible v = T.rec T.squash₁ (λ u → T.map (u ,_) (covers _ (vanishes u v))) exists

      abstract
        kernel : (x : fst X) → Zero (fst f x) → fst g x ≡ false
        kernel x = T.rec (B.is-set _ _) λ { (y , e , h) →
          sym (B.+IdR _) ∙ cong (fst g x B.+_) (sym h) ∙ sym (pres· (snd g) x y)
          ∙ base-zero (x A.+ y) (pres· (snd f) x y ∙ cong (fst f x M.+_) e ∙ two _) }

        same : (v : fst V) (a b : Reading v) → fst g (fst (snd a)) ≡ fst g (fst (snd b))
        same v (a , x , e) (b , y , h) = equal (fst g x) (fst g y)
          (sym (pres· (snd g) x y) ∙ kernel (x A.+ y)
            (subst Zero (sym step) (difference a b (fst δ v))))
          where
          equal : (a b : Bool) → a B.+ b ≡ false → a ≡ b
          equal false false t = refl
          equal true true t = refl
          equal true false t = Empty.rec (true≢false t)
          equal false true t = Empty.rec (true≢false t)
          step : fst f (x A.+ y) ≡ fst (lift a) (fst δ v) M.+ fst (lift b) (fst δ v)
          step = pres· (snd f) x y ∙ cong₂ M._+_ e h ∙ pair _ _ _
            where
            pair : (a b c : fst V) → (a M.+ b) M.+ (a M.+ c) ≡ b M.+ c
            pair a b c = M.+Assoc _ _ _ ∙ cong (M._+ c)
              (cong (M._+ a) (M.+Comm a b) ∙ sym (M.+Assoc _ _ _) ∙ cong (b M.+_) (two a) ∙ M.+IdR _)

      evaluate : fst V → Bool
      evaluate v = T.rec→Set B.is-set {A = Reading v} (λ a → fst g (fst (snd a))) (same v) (possible v)

      abstract
        value : (u : Family) (v : fst V) (x : fst X) →
          fst f x ≡ fst (adjust u) v → evaluate v ≡ fst g x
        value u v x e = cong
          (T.rec→Set B.is-set {A = Reading v} (λ a → fst g (fst (snd a))) (same v))
          (T.squash₁ (possible v) T.∣ u , x , e ∣₁)

        hom : IsGroupHom (snd (AbGroup→Group V)) evaluate (snd (AbGroup→Group Scalars))
        hom = makeIsGroupHom λ a b → T.rec (B.is-set _ _) (λ u →
          T.rec2 (B.is-set _ _) (λ { (x , e) (y , h) →
            value u (a M.+ b) (x A.+ y) (pres· (snd f) x y
              ∙ cong₂ M._+_ e h ∙ sym (pres· (snd (adjust u)) a b))
            ∙ pres· (snd g) x y ∙ cong₂ B._+_ (sym (value u a x e)) (sym (value u b y h)) })
          (covers _ (vanishes u a)) (covers _ (vanishes u b))) exists

    character : AbGroupHom V Scalars
    character = evaluate , hom

    abstract
      -- The chosen section lies in the kernel over every fixed point
      -- of the endomorphism that the correction lifts.
      annihilates : (u : Family) (z : fst D) → fst d z ≡ z →
        fst character (fst (lift u) z) ≡ false
      annihilates u z h = value u v A.0g (pres1 (snd f) ∙ sym
        (cong (v M.+_) (cong (fst (lift u)) (reads u z ∙ h)) ∙ two v)) ∙ pres1 (snd g)
        where
        v : fst V
        v = fst (lift u) z

      agrees : (x : fst X) → fst character (fst f x) ≡ fst g x
      agrees x = T.rec (B.is-set _ _) (λ u → value u _ x
        (sym (cong (fst f x M.+_) (cong (fst (lift u)) (lands x)
          ∙ pres1 (snd (lift u))) ∙ M.+IdR _))) exists

  open Correction

  abstract
    combine : (a b c d : fst V) → (a M.+ b) M.+ (c M.+ d) ≡ (a M.+ c) M.+ (b M.+ d)
    combine a b c d = M.+Assoc _ _ _ ∙ cong (M._+ d)
      (sym (M.+Assoc a b c) ∙ cong (a M.+_) (M.+Comm b c) ∙ M.+Assoc a c b)
      ∙ sym (M.+Assoc _ _ _)

  join : {d e : AbGroupHom D D} → Correction d → Correction e →
    Correction (addGroupHom D D d e)
  Family (join p q) = Family p × Family q
  exists (join p q) = T.map2 _,_ (exists p) (exists q)
  lift (join p q) (u , v) = addGroupHom D V (lift p u) (lift q v)
  reads (join p q) (u , v) x = pres· (snd δ) (fst (lift p u) x) (fst (lift q v) x)
    ∙ cong₂ N._+_ (reads p u x) (reads q v x)
  difference (join p q) (u , v) (w , t) x = subst Zero
    (sym (combine (fst (lift p u) x) (fst (lift q v) x) (fst (lift p w) x) (fst (lift q t) x)))
    (plus _ _ (difference p u w x) (difference q v t x))

  module One (exp : Two D) (b : fst D) (r : AbGroupHom D Scalars) where
    private module R = ProbeDecoder.At D exp using (line; scale)
    observe = compGroupHom r (R.line b)

    make : (F : Type) (a : T.∥ F ∥₁) (mark : F → fst V)
      (image : (x : F) → fst δ (mark x) ≡ b)
      (change : (x y : F) → Zero (mark x M.+ mark y)) → Correction observe
    Family (make F a m e d) = F
    exists (make F a m e d) = a
    lift (make F a m e d) x = compGroupHom r (S.line (m x))
    reads (make F a m e d) x y = proof (fst r y)
      where
      proof : (z : Bool) → fst δ (S.scale (m x) z) ≡ R.scale b z
      proof false = pres1 (snd δ)
      proof true = e x
    difference (make F a m e d) x y v = proof (fst r v)
      where
      proof : (z : Bool) → Zero (S.scale (m x) z M.+ S.scale (m y) z)
      proof false = subst Zero (sym (M.+IdL _)) base
      proof true = d x y

  -- A numerical reading on a secondary family can be absorbed into
  -- the chosen representatives by adding one unit of the base character.
  module Shift (u : fst X) (live : fst g u ≡ true) (lands : fst δ (fst f u) ≡ N.0g) where
    private
      adjust : Bool → fst X
      adjust false = A.0g
      adjust true = u

      measured : (b : Bool) → fst g (adjust b) ≡ b
      measured false = pres1 (snd g)
      measured true = live

      vanishes : (b : Bool) → fst δ (fst f (adjust b)) ≡ N.0g
      vanishes false = cong (fst δ) (pres1 (snd f)) ∙ pres1 (snd δ)
      vanishes true = lands

    move : fst V → Bool → fst V
    move x b = x M.+ fst f (adjust b)

    abstract
      recover : (w : AbGroupHom V Scalars) → ((x : fst X) → fst w (fst f x) ≡ fst g x) →
        (x : fst V) (b : Bool) → fst w (move x b) ≡ false → fst w x ≡ b
      recover w along x b e = sym (B.+IdR _) ∙ cong (fst w x B.+_) (sym (twice b))
        ∙ B.+Assoc _ _ _ ∙ cong (B._+ b)
          (cong (fst w x B.+_) (sym (along (adjust b) ∙ measured b))
            ∙ sym (pres· (snd w) x _) ∙ e) ∙ B.+IdL _
        where
        twice : (r : Bool) → r B.+ r ≡ false
        twice false = refl
        twice true = refl

      preserves : (x : fst V) (b : Bool) → fst δ (move x b) ≡ fst δ x
      preserves x b = pres· (snd δ) x (fst f (adjust b)) ∙ cong (fst δ x N.+_) (vanishes b) ∙ N.+IdR _

      zero : (x y : fst V) (a b : Bool) →
        T.∥ Σ[ t ∈ fst X ] (fst f t ≡ x M.+ y) × (fst g t ≡ a B.+ b) ∥₁ →
        Zero (move x a M.+ move y b)
      zero x y a b = T.map λ { (t , p , q) → (t A.+ (adjust a A.+ adjust b)) ,
        pres· (snd f) t _ ∙ cong₂ M._+_ p (pres· (snd f) _ _) ∙ sym (combine _ _ _ _) ,
        pres· (snd g) t _ ∙ cong₂ B._+_ q (pres· (snd g) _ _ ∙ cong₂ B._+_ (measured a) (measured b))
        ∙ twice (a B.+ b) }
        where
        twice : (x : Bool) → x B.+ x ≡ false
        twice false = refl
        twice true = refl
