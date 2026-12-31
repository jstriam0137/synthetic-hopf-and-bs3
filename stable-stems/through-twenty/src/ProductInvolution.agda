{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProductInvolution where

-- In C_(2d) × C₂ a homomorphism detecting the second generator and
-- killing d times the first has a unique nonzero involution in its kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; _·_; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import CyclicInvolutionMatch as Match
open IsGroupHom

module At (n d : ℕ) (size : 2 · d ≡ 2 + n) where
  M = C (2 + n)
  G = M ⊕ C 2
  private
    module A = GroupStr (snd M)
    module B = GroupStr (snd G)
    module U = Chart (suc n) M idGroupEquiv
    module S = Match.At {M} (suc n) idGroupEquiv d size
    p : GroupHom G M
    p = fst , makeIsGroupHom (λ _ _ → refl)
    j : GroupHom M G
    j = (λ x → x , fzero) , makeIsGroupHom (λ x y → refl)

  a : fst G
  a = fone , fzero
  b : fst G
  b = fzero , fone
  w = pos d ℤ[ M ]· fone
  module With {Y : Group₀} (f : GroupHom G Y)
    (killed : isInKer f (pos d ℤ[ G ]· a)) (seen : ¬ isInKer f b)
    (nonzero : ¬ (w ≡ A.1g)) where
    private
      module D = GroupStr (snd Y)
      abstract
        two : Period 2 M w
        two = sym (multiply M fone 2 d) ∙ cong (λ z → pos z ℤ[ M ]· fone) size ∙ U.period fone

        off : (x : fst M) → Period 2 M x → isInKer f (x , fzero)
        off x t with discreteFin x A.1g
        ... | yes e = cong (fst (compGroupHom j f)) e ∙ pres1 (snd f)
        ... | no u = cong (fst f) (cong (fst j) (S.unique x w t two u nonzero)
          ∙ homPresℤ· j fone (pos d)) ∙ killed

        last : (x : fst M) (y : fst (C 2)) → Period 2 M x →
          isInKer f (x , y) → y ≡ fzero
        last x = ℤ/2-elim
          {A = λ y → Period 2 M x → isInKer f (x , y) → y ≡ fzero}
          (λ _ _ → refl)
          (λ t h → Empty.rec (seen (sym (D.·IdL _) ∙ cong (D._· fst f b) (sym (off x t))
            ∙ sym (pres· (snd f) (x , fzero) b)
            ∙ cong (fst f) (≡-× (A.·IdR x) refl) ∙ h)))

    abstract
      identify : (x : fst G) → Period 2 G x → isInKer f x → ¬ (x ≡ B.1g) →
        x ≡ pos d ℤ[ G ]· a
      identify (x , y) t h nz =
        let u = send {n = 2} p (x , y) t
            q = last x y u h
        in ≡-× (S.unique x w u two (λ e → nz (≡-× e q)) nonzero) q ∙ homPresℤ· j fone (pos d)

  -- Apply the recognition test inside an embedded product, without
  -- requiring an inverse on the ambient group.
  module Along {H Y : Group₀} (h : GroupHom G H) (mono : isInjective h) (f : GroupHom H Y)
    (annihilated : isInKer f (pos d ℤ[ H ]· fst h a)) (seen : ¬ isInKer f (fst h b))
    (large : ¬ Period d H (fst h a)) where
    private
      module L = GroupStr (snd H)
      k = compGroupHom h f
      module Test = With k (cong (fst f) (homPresℤ· h a (pos d)) ∙ annihilated) seen
        (λ e → large (sym (homPresℤ· h a (pos d))
          ∙ cong (fst h) (sym (homPresℤ· j fone (pos d)) ∙ cong (fst j) e) ∙ pres1 (snd h)))

    abstract
      identify : (x : fst G) → Period 2 H (fst h x) → isInKer f (fst h x) →
        ¬ (fst h x ≡ L.1g) → fst h x ≡ pos d ℤ[ H ]· fst h a
      identify x t z nz = cong (fst h)
        (Test.identify x (mono _ (homPresℤ· h x (pos 2) ∙ t)) z
          (λ e → nz (cong (fst h) e ∙ pres1 (snd h)))) ∙ homPresℤ· h a (pos d)

  module Within {H Y : Group₀} (c : Comm H) (p : ℕ)
    (e : GroupEquiv G (Torsion.group H c p)) (f : GroupHom H Y)
    (x y : fst H)
    (left : fst (fst (fst e) a) ≡ x) (right : fst (fst (fst e) b) ≡ y)
    (annihilated : isInKer f (pos d ℤ[ H ]· x)) (seen : ¬ isInKer f y)
    (large : ¬ Period d H x) where
    private
      module L = GroupStr (snd H)
      module Tor = Torsion H c p
      h : GroupHom G H
      h = compGroupHom (GroupEquiv→GroupHom e) (fst , makeIsGroupHom (λ _ _ → refl))
      mul : fst H → fst H
      mul t = pos d ℤ[ H ]· t

      abstract
        mono : isInjective h
        mono v z = sym (retEq (fst e) v)
          ∙ cong (invEq (fst e)) (kerGroup≡ Tor.scale z ∙ sym (pres1 (snd e)))
          ∙ retEq (fst e) _

      module Image = Along h mono f
        (cong (fst f) (cong mul left) ∙ annihilated)
        (λ t → seen (cong (fst f) (sym right) ∙ t))
        (λ t → large (cong mul (sym left) ∙ t))

    abstract
      identify : (w : fst H) → Period p H w → Period 2 H w →
        isInKer f w → ¬ (w ≡ L.1g) → w ≡ pos d ℤ[ H ]· x
      identify w q t z nz = sym reads ∙ Image.identify v
        (subst (Period 2 H) (sym reads) t) (cong (fst f) reads ∙ z)
        (λ r → nz (sym reads ∙ r)) ∙ cong mul left
        where
        v : fst G
        v = invEq (fst e) (w , q)
        reads : fst h v ≡ w
        reads = cong fst (secEq (fst e) (w , q))
