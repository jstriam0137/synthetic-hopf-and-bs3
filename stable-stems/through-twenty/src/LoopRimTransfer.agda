{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopRimTransfer where

-- Compare twice the identity with a map through a lower column.
-- Once the bottom is matched, the two error terms are a chosen
-- secondary coordinate and a single map out of the homotopy fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; invGroupIso; GroupIso→GroupHom)
open import LoopResidual using (plus; minus; add; difference; post; module Over)
import LoopConnecting
import AdditiveAdjunction
import EtaAdjointBoundary
import StemSeven.EtaPre as Pre
open IsGroupHom

module On {A B Y Z : Pointed₀} (f : A →∙ B) (conn : isConnected 3 (typ (fiber∙ f)))
  (r : B →∙ Ω Y) (h : B →∙ A) (v : B →∙ Z) (q : A →∙ Z) (agree : v ∘∙ f ≡ q) where

  via = r ∘∙ (f ∘∙ h)
  first = minus (plus r r) via

  module With (j : Z →∙ Ω Y) (e : j ∘∙ q ≡ first ∘∙ f) where
    g = minus first (j ∘∙ v)

    private
      abstract
        vanishes : g ∘∙ f ≡ const∙ _ _
        vanishes = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
          cong (λ z → fst first (fst f x) ∙ sym (fst z x))
            (∘∙-assoc j v f ∙ cong (j ∘∙_) agree ∙ e)
          ∙ rCancel _)

    module R = Over f g vanishes
    module At (n : ℕ) where
      module L = LoopConnecting.On f conn n
      module U = AdditiveAdjunction.On.At (Ω Y) n
      module D = GroupStr (snd (π'Gr (suc n) (Ω Y)))
      γ = compGroupHom (π'∘∙Hom n R.factor) (GroupIso→GroupHom (invGroupIso U.adj))
      read = fst (π'∘∙Hom (suc n) r)
      observe = fst (π'∘∙Hom (suc n) v)
      inc = fst L.i
      apply = fst (π'∘∙Hom (suc n) h)
      adjust = fst (π'∘∙Hom (suc n) j)

      abstract
        formula : (x : π' (suc (suc n)) B) → read x D.· read x ≡
          (fst γ (fst L.δ x) D.· adjust (observe x)) D.· read (inc (apply x))
        formula x = sym (add (suc n) r r x)
          ∙ difference (suc n) (plus r r) via x
          ∙ cong₂ D._·_ (difference (suc n) first (j ∘∙ v) x
             ∙ cong₂ D._·_ (sym (Iso.ret (fst U.adj) _)
                ∙ cong (Iso.inv (fst U.adj)) (R.through n x))
                 (post (suc n) j v x))
            (post (suc n) r (f ∘∙ h) x ∙ cong read (post (suc n) f h x))

    abstract
      natural : {m n : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ (suc n))
        (x : π' (suc n) (fiber∙ f)) →
        fst (Pre.With.At.by a (Ω Y)) (fst (At.γ n) x) ≡
        fst (At.γ m) (ST.map (_∘∙ a) x)
      natural {m} {n} a x = sym (Iso.ret b _)
        ∙ cong (Iso.inv b) (EtaAdjointBoundary.With.down a (Ω Y) (fst (At.γ n) x)
          ∙ cong (ST.map (_∘∙ a)) (Iso.sec (fst (At.U.adj n)) (fst (π'∘∙Hom n R.factor) x))
          ∙ compare x)
        where
        b : Iso (π' (suc (suc m)) (Ω Y)) (π' (suc m) (Ω (Ω Y)))
        b = fst (At.U.adj m)
        compare : (x : π' (suc n) (fiber∙ f)) →
          ST.map (_∘∙ a) (fst (π'∘∙Hom n R.factor) x) ≡ fst (π'∘∙Hom m R.factor) (ST.map (_∘∙ a) x)
        compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂ (∘∙-assoc R.factor u a)
