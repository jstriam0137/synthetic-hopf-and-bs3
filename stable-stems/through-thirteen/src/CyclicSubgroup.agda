{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicSubgroup where

-- A marked subgroup can have a specified generator even when the
-- ambient cyclic group is known only up to propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; isEquiv; isPropIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm; ·-assoc; inj-sm·)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient; zero-charac-gen; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import StemSeven.Cyclic120 using (module Chart)

module Factor (k m N : ℕ) (size : suc (suc k) · suc m ≡ suc N) (A : Group₀) (c : Comm A)
  (a : fst A) where
  module K = Torsion A c (suc (suc k))
  private
    n = suc (suc k)
    r = suc m
    M = suc N
    module G = GroupStr (snd A)
    module B = GroupStr (snd K.group)
    C = ℤGroup/ n
    module F = GroupStr (snd C)

    opaque
      cancel : (i : ℕ) → (i · r) mod M ≡ 0 → i mod n ≡ 0
      cancel i p = cong (_mod n) eq ∙ zero-charac-gen n q
        where
        q : ℕ
        q = quotient (i · r) / M
        eq : i ≡ q · n
        eq = inj-sm· {m = m} {l = i} {n = q · n}
          (·-comm r i ∙ sym (≡remainder+quotient M (i · r))
           ∙ cong (_+ M · q) p ∙ cong (_· q) (sym size ∙ ·-comm n r)
           ∙ sym (·-assoc r n q) ∙ cong (r ·_) (·-comm n q))

  Extension = Σ[ e ∈ GroupEquiv (ℤGroup/ M) A ] pos r ℤ[ A ]· Chart.generator N A e ≡ a

  module Marked (witness : T.∥ Extension ∥₁) where
    private
      opaque
        period : pos n ℤ[ A ]· a ≡ G.1g
        period = T.rec (G.is-set _ _) (λ { (e , p) →
          cong (pos n ℤ[ A ]·_) (sym p) ∙ sym (multiply A _ n r)
          ∙ cong (λ j → pos j ℤ[ A ]· Chart.generator N A e) size
          ∙ Chart.period N A e _ }) witness

      z : fst K.group
      z = a , period
      include : GroupHom K.group A
      include = fst , makeIsGroupHom (λ _ _ → refl)
      f : GroupHom C K.group
      f = Generated.hom K.group z (suc k) (kerGroup≡ K.scale (homPresℤ· include z (pos n) ∙ period))

      module Proof (w : Extension) where
        module E = Chart N A (fst w)

        opaque
          inj : isInjective f
          inj i p = toℕ-injective {k = n} (sym (<→mod≡id _ n
            (<ᵗ→< {n = fst i} {m = n} (snd i))) ∙ cancel (fst i) (E.detect (fst i · r)
              (multiply A E.generator (fst i) r ∙ cong (pos (fst i) ℤ[ A ]·_) (snd w)
                ∙ sym (homPresℤ· include z (pos (fst i))) ∙ cong fst p)))

      one : fst C
      one = 1 , tt

    at-one : fst (fst f one) ≡ a
    at-one = G.·IdR _

    opaque
      onto : (w : Extension) → isSurjective f
      onto (e , p) y = T.∣ pos j ℤ[ C ]· one , kerGroup≡ K.scale
        (cong fst (homPresℤ· f one (pos j)) ∙ homPresℤ· include (fst f one) (pos j)
         ∙ cong (pos j ℤ[ A ]·_) (at-one ∙ sym p)
         ∙ sym (multiply A g j r) ∙ cong (λ i → pos i ℤ[ A ]· g) (·-comm j r)
         ∙ multiply A g r j ∙ cong (pos r ℤ[ A ]·_) (Chart.generates N A e (fst t)) ∙ snd t) ∣₁
        where
        g : fst A
        g = Chart.generator N A e
        t : Σ[ v ∈ fst A ] pos r ℤ[ A ]· v ≡ fst y
        t = Chart.divide N A e (suc k) r size (fst y) (snd y)
        j : ℕ
        j = fst (invEq (fst e) (fst t))

      complete : isEquiv (fst f)
      complete = T.rec (isPropIsEquiv _) (λ w → snd (fst
        (BijectionIsoToGroupEquiv (bijIso f (Proof.inj w) (onto w))))) witness

    chart : GroupEquiv C K.group
    chart = (fst f , complete) , snd f

    mark : fst (fst (fst chart) (1 , tt)) ≡ a
    mark = at-one

open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open IsGroupHom

-- An inhabited, translation-invariant subset of a fibre is the
-- entire fibre. A point identifies that fibre with the kernel.
module Orbit {X Y : Group₀} (f : GroupHom X Y) (target : fst Y)
  (P : fst X → Type₀) (prop : (x : fst X) → isProp (P x))
  (over : (x : fst X) → P x → fst f x ≡ target)
  (let S = Σ[ x ∈ fst X ] P x)
  (act : (c : S) (a : fst (kerGroup f)) →
    P (GroupStr._·_ (snd X) (fst c) (fst a))) where
  module X = GroupStr (snd X)
  module Y = GroupStr (snd Y)
  difference : (c : S) (y : fst X) → fst f y ≡ target → fst (kerGroup f)
  difference (x , p) y q = X.inv x X.· y ,
    pres· (snd f) _ _ ∙ cong₂ Y._·_
      (presinv (snd f) x ∙ cong Y.inv (over x p)) q ∙ Y.·InvL _

  undo : (x y : fst X) → x X.· (X.inv x X.· y) ≡ y
  undo x y = X.·Assoc _ _ _ ∙ cong (X._· y) (X.·InvR x) ∙ X.·IdL y

  opaque
    fibre : T.∥ S ∥₁ → (y : fst X) → P y ≡ (fst f y ≡ target)
    fibre build y = hPropExt (prop y) (Y.is-set _ _) (over y) λ q →
      T.rec (prop y) (λ c → subst P (undo (fst c) y) (act c (difference c y q))) build

  module At (c : S) where
    add : fst (kerGroup f) → S
    add a = fst c X.· fst a , act c a
    sub : S → fst (kerGroup f)
    sub (y , p) = difference c y (over y p)

    action : fst (kerGroup f) ≃ S
    action = isoToEquiv (iso add sub
      (λ y → Σ≡Prop prop (undo (fst c) (fst y)))
      (λ a → kerGroup≡ f
        (X.·Assoc _ _ _ ∙ cong (X._· fst a) (X.·InvL (fst c)) ∙ X.·IdL _)))
