{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenSecond where

-- The corrected representative on S¹² actually desuspends.

open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module EighteenTwelveDescent where
  -- On S¹⁵ the reverse bracket, multiplied by 126, descends to
  -- S¹¹. Both ambiguity groups descend that far too, by the
  -- existing k=11 and k=15 suspension equivalences.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Subgroup using (isSubgroup; isSubgroupIm)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StableStems.Range using (module Stem)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (ν)
  open import SuspensionComposition using (iterate; module Post)
  open import EighteenTwelveBracket using (module P; M)
  open import EighteenTwelveTransport
  open import EighteenTwelveDouble using (A₁₃; E₁₂)
  open import EighteenTwelveEta using (double; descend)
  import RightSuspension
  import ElevenStability
  import FifteenUpperClosed as Fifteen
  import EighteenMiddleColumns as Column
  open IsGroupHom

  private
    e = compGroupEquiv Column.first Column.second
    lower = iterate 28 10 4
    module S = isSubgroup (isSubgroupIm lower) using (inv-closed; op-closed)
    module R = RightSuspension.Along 20 27 10 (σ 12) using (by; natural)
    i = compGroupEquiv ElevenStability.eleven (Stem.stabilize 11 2)
    j = compGroupEquiv Fifteen.through (Stem.step 15 0)

    abstract
      before : (x : fst C.L) → isInIm lower (fst C.pre x)
      before x =
        let u = invEq (fst i) x in
        T.∣ fst R.by u , R.natural 4 u ∙ cong (fst C.pre) (secEq (fst i) x) ∣₁

      after : (x : fst C.R) → isInIm lower (fst C.post x)
      after x =
        let u = invEq (fst j) x in
        T.∣ fst (π'∘∙Hom 28 (ν 6)) u ,
          Post.natural 28 13 10 (ν 6) 4 u ∙ cong (fst C.post) (secEq (fst j) x) ∣₁

      multiple : (x : fst X) → isInIm lower (pos 126 ℤ[ X ]· x)
      multiple x = let y = pos 63 ℤ[ A₁₃ ]· invEq (fst e) x in
        T.map (λ { (v , q) → v , cong (fst (fst e)) q
          ∙ homPresℤ· (GroupEquiv→GroupHom e) y (pos 2)
          ∙ cong (pos 2 ℤ[ X ]·_) (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 63)
            ∙ cong (pos 63 ℤ[ X ]·_) (secEq (fst e) x))
          ∙ sym (multiply X x 2 63) }) (descend y)

      whole : (x : fst M) → P.Member x → isInIm lower (G.inv (fst up x))
      whole x p = T.rec T.squash₁ (λ { (z , m , _) → T.rec T.squash₁
        (λ { (u , v , t) → subst (isInIm lower) t
          (S.op-closed (before u) (S.op-closed (multiple z) (after v))) })
        (C.difference (pos 126 ℤ[ X ]· z , m) (G.inv (fst up x) , transport-member x p)) }) reference

  abstract
    desuspends : (x : fst M) → P.Member x → isInIm double (fst E₁₂ x)
    desuspends x p = T.map (λ { (v , q) → v , sym (Cubical.Foundations.Equiv.retEq (fst e) (fst double v))
      ∙ cong (invEq (fst e)) q ∙ Cubical.Foundations.Equiv.retEq (fst e) (fst E₁₂ x) })
      (subst (isInIm lower) (GroupTheory.invInv X (fst up x)) (S.inv-closed (whole x p)))

private module FiniteDesuspension where
  -- Suppose g has a finite list covering its kernel and H detects
  -- membership in the image of the injection f. For any b with gb
  -- in the image of gf, the lift through gf can be chosen by a
  -- finite search even if the kernel of gf is nontrivial.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Fin.Base using (Fin; any?)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Relation.Nullary using (Discrete; yes; no)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  import Cubical.Algebra.Group.Properties
  open IsGroupHom

  module Along {A B C D Z : Group₀} {n : ℕ}
      (f : GroupHom A B) (g : GroupHom B C) (H : GroupHom B Z)
      (injective : isInjective f)
      (suspends : (x : fst A) → isInKer H (fst f x))
      (exact : (x : fst B) → isInKer H x → isInIm f x)
      (P : GroupHom D B) (killed : (x : fst D) → isInKer g (fst P x))
      (kernel : (x : fst B) → isInKer g x → isInIm P x)
      (e : Fin n ≃ fst D) (dec : Discrete (fst Z)) where
    d = compGroupHom f g

    private
      module X = GroupStr (snd B)
      module Y = GroupStr (snd C)
      module W = GroupStr (snd Z)
      at : Fin n → fst B
      at i = fst P (fst e i)

      abstract
        possible : (b : fst B) → isInIm d (fst g b) →
          T.∥ Σ[ i ∈ Fin n ] fst H (at i) ≡ fst H b ∥₁
        possible b = T.rec T.squash₁ (λ { (v , t) →
          T.map (λ { (u , l) → invEq e u , cong (fst H) (cong (fst P) (secEq e u) ∙ l)
              ∙ pres· (snd H) b (X.inv (fst f v)) ∙ cong (fst H b W.·_)
                (presinv (snd H) (fst f v) ∙ cong W.inv (suspends v)
                  ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g Z)
              ∙ W.·IdR _ })
            (kernel (b X.· X.inv (fst f v))
              (pres· (snd g) b (X.inv (fst f v)) ∙ cong (fst g b Y.·_)
                (presinv (snd g) (fst f v) ∙ cong Y.inv t) ∙ Y.·InvR _)) })

        choose : (b : fst B) → isInIm d (fst g b) → Σ[ i ∈ Fin n ] fst H (at i) ≡ fst H b
        choose b p with any? {n = n} {P = λ i → fst H (at i) ≡ fst H b} (λ i → dec (fst H (at i)) (fst H b))
        ... | yes a = a
        ... | no a = Empty.rec (T.rec Empty.isProp⊥ a (possible b p))

        unique : (x : fst B) → isInKer H x → Σ[ u ∈ fst A ] fst f u ≡ x
        unique x t = T.rec (λ u v → Σ≡Prop (λ _ → X.is-set _ _)
          (isInjective→isMono f injective {fst u} {fst v} (snd u ∙ sym (snd v)))) (λ v → v) (exact x t)

    abstract
      desuspend : (b : fst B) → isInIm d (fst g b) → Σ[ u ∈ fst A ] fst d u ≡ fst g b
      desuspend b t =
        let i , q = choose b t
            y = X.inv (at i)
            u , p = unique (y X.· b) (pres· (snd H) y b ∙ cong (W._· fst H b)
              (presinv (snd H) (at i) ∙ cong W.inv q) ∙ W.·InvL _)
        in u , cong (fst g) p ∙ pres· (snd g) y b ∙ cong (Y._· fst g b)
          (presinv (snd g) (at i) ∙ cong Y.inv (killed (fst e i))
            ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g C) ∙ Y.·IdL _

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (EquivPresDiscrete)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import MarkedSeventh using (seventh-stem)
open import NuStarUnstableDetection using (project)
open import SuspensionComposition using (iterate)
open import EighteenTwelveDouble using (E₁₁; E₁₂; H₁₂; module J)
open import EighteenTwelveEta using (double)
open import EighteenElevenMono using (injective)
open import EighteenBinaryBounds using (module Twelve) renaming (A to Sphere)
open EighteenTwelveDescent using (desuspends)
import EighteenTwelveSelection as S

open IsGroupHom

private
  module D = FiniteDesuspension.Along {n = 240} E₁₁ E₁₂ H₁₂ injective J.suspends J.exact
    Twelve.Current.attaching Twelve.Current.killed (Twelve.Current.preimage (4 , refl) (3 , refl))
    (fst (seventh-stem 14)) (EquivPresDiscrete (fst (seventh-stem 12)) discreteFin) using (desuspend)
  module X = GroupStr (snd (Sphere 11))

  abstract
    lift₁₁ : Σ[ x ∈ fst (Sphere 11) ] fst double x ≡ fst E₁₂ S.generator
    lift₁₁ = D.desuspend S.generator (desuspends S.generator S.member)

lower : fst (Sphere 11)
lower = fst lift₁₁

generator : fst (Sphere 11)
generator = X.inv lower

stable = compGroupHom (iterate 28 10 6) project

abstract
  suspends : fst double lower ≡ fst E₁₂ S.generator
  suspends = snd lift₁₁
