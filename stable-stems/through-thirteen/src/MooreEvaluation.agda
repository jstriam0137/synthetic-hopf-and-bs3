{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEvaluation where

-- For a fixed attaching map t the extension of η defines a
-- homomorphism π₁₁(Cof t) → π₁₂(S³) independent of that extension
-- on *all* input classes. The coextension can thus be supplied up
-- to homotopy, with no choice of λ or defining nullhomotopies.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import LowMooreAdjoint using (S; s; up; down; natural; lower-null; composition; cancel)
open import LowMooreSource using (K; ν′; Coextension; coextension)
open import LowMooreAttach using (Extension)
open import SuspendedEtaChain using (η₃)
open import SuspendedClasses using (normalize)
open import NineGeometric using (A)
open import NineDetector using (Choice)
open import NinthSelector using (Outside; outside-prop)
open import MuClassification using (Candidate; with-representative; module Charts)
import LowMooreBracket as B
import LowMooreMu
import MuAnnihilate
import NinthSearch
import Puppe
open IsGroupHom

private
  module X = GroupStr (snd A)
  Y = S₊∙ 3
  module L = Puppe.Loops Y
  module R = Puppe.Spheres (S₊∙ 2)
  module H = GroupStr (snd (L.H (S₊∙ 11)))

  opaque
    outside : (c : Candidate) → Outside ∣ LowMooreMu.Candidate.μ₃ c ∣₂
    outside c = (λ p → fzero≠fone {k = 0} (cong snd (sym (retEq e ((0 , tt) , (0 , tt)))
      ∙ cong (invEq e) (pres1 (snd chart) ∙ sym p ∙ sym (snd m))
      ∙ retEq e ((0 , tt) , (1 , tt))))) ,
      λ p → fzero≠fone {k = 0} (cong snd (sym (retEq e ((1 , tt) , (0 , tt)))
        ∙ cong (invEq e) (Charts.mark (fst m) ∙ sym p ∙ sym (snd m))
        ∙ retEq e ((0 , tt) , (1 , tt))))
      where
      m : MuClassification.Marked c
      m = with-representative c
      chart : GroupEquiv MuClassification.K A
      chart = Charts.twelve-three (fst m)
      e : fst MuClassification.K ≃ fst A
      e = fst chart

module At (a : Extension η₃ ν′) where
  open Extension a
  module P = L.Sequence t
  Q = P.C.Cofiber
  G = π'Gr 10 Q
  private
    module U = GroupStr (snd (L.H Q))
    module V = GroupStr (snd (L.H Y))
    Ext = Σ[ f ∈ (Q →∙ Ω Y) ] f ∘∙ P.C.quotient ≡ down η₃
    extensions : T.∥ Ext ∥₁
    extensions = T.map (λ p → P.C.specified-extension (down η₃) p ,
      P.C.specified-extension-codomain (down η₃) p)
      (Iso.fun ST.PathIdTrunc₀Iso (lower-null η₃ t left))

    eval : Ext → GroupHom G A
    eval e = compGroupHom (suspMapπ'Hom 10) (π'∘∙Hom 11 (up (fst e)))

    opaque
      formula : (e : Ext) (γ : S₊∙ 11 →∙ Q) → fst (eval e) ∣ γ ∣₂ ≡ ∣ up (fst e) ∘∙ s γ ∣₂
      formula e γ = cong (fst (π'∘∙Hom 11 (up (fst e)))) (sym (cong ∣_∣₂ (normalize 10 γ)))

      vanishes : (γ : S₊∙ 11 →∙ Q) (w : fst (L.H (S (S K)))) →
        fst (L.pull γ) (fst P.collapse w) ≡ H.1g
      vanishes γ = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (∘∙-assoc g top γ ∙ sym (cong (_∘∙ (top ∘∙ γ)) (Iso.ret ΩSuspAdjointIso g)))
          ∙ lower-null (up g) (top ∘∙ γ) (MuAnnihilate.zero (up g) (s (top ∘∙ γ)))
        where
        top : Q →∙ S (S K)
        top = B.On.top K η₃ t (const∙ (S₊∙ 9) K)

      fixed : (γ : S₊∙ 11 →∙ Q) (e d : Ext) → ∣ fst e ∘∙ γ ∣₂ ≡ ∣ fst d ∘∙ γ ∣₂
      fixed γ (f , p) (g , q) = GroupTheory.·CancelR (L.H (S₊∙ 11)) (H.inv ∣ g ∘∙ γ ∣₂)
        (cong (∣ f ∘∙ γ ∣₂ H.·_) (sym (presinv (snd (L.pull γ)) ∣ g ∣₂))
          ∙ sym (pres· (snd (L.pull γ)) ∣ f ∣₂ (U.inv ∣ g ∣₂))
          ∙ T.rec (H.is-set _ _) (λ { (w , r) → cong (fst (L.pull γ)) (sym r) ∙ vanishes γ w })
            (ker∈im (P.at-cone (∣ f ∣₂ U.· U.inv ∣ g ∣₂))
              (pres· (snd P.restrict) ∣ f ∣₂ (U.inv ∣ g ∣₂)
                ∙ cong₂ V._·_ (cong ∣_∣₂ (p ∙ sym q)) (presinv (snd P.restrict) ∣ g ∣₂)
                ∙ V.·InvR _))
          ∙ sym (H.·InvR ∣ g ∘∙ γ ∣₂))

      independent : (e d : Ext) (z : fst G) → fst (eval e) z ≡ fst (eval d) z
      independent e d = ST.elim (λ _ → ST.isSetPathImplicit) λ γ →
        formula e γ ∙ sym (cong ∣_∣₂ (natural (fst e) γ)) ∙ cong (ST.map up) (fixed γ e d)
        ∙ cong ∣_∣₂ (natural (fst d) γ) ∙ sym (formula d γ)

    select : (z : fst G) → T.∥ Ext ∥₁ → fst A
    select z = T.rec→Set X.is-set (λ e → fst (eval e) z) (λ e d → independent e d z)
    value : fst G → fst A
    value z = select z extensions
    computes : (e : Ext) (z : fst G) → value z ≡ fst (eval e) z
    computes e z = cong (select z) (T.squash₁ extensions T.∣ e ∣₁)

  read : GroupHom G A
  read = value , makeIsGroupHom λ x y → T.rec (X.is-set _ _) (λ e →
    computes e (GroupStr._·_ (snd G) x y) ∙ pres· (snd (eval e)) x y
      ∙ sym (cong₂ X._·_ (computes e x) (computes e y))) extensions

  opaque
    on-bottom : (u : S₊∙ 11 →∙ Y) → fst read ∣ P.C.quotient ∘∙ u ∣₂ ≡ ∣ η₃ ∘∙ s u ∣₂
    on-bottom u = T.rec (X.is-set _ _) (λ e →
      computes e ∣ P.C.quotient ∘∙ u ∣₂ ∙ formula e (P.C.quotient ∘∙ u)
      ∙ cong ∣_∣₂ (cong (up (fst e) ∘∙_) (composition P.C.quotient u)
        ∙ sym (∘∙-assoc (up (fst e)) (s P.C.quotient) (s u))
        ∙ cong (_∘∙ s u) (sym (natural (fst e) P.C.quotient) ∙ cong up (snd e) ∙ cancel η₃)))
      extensions

  projection = B.On.top K η₃ t (const∙ (S₊∙ 9) K)
  Lifts : fst G → Type₀
  Lifts z = T.∥ Σ[ v ∈ Coextension ]
    fst (π'∘∙Hom 10 projection) z ≡ ∣ s (s (Coextension.v v)) ∣₂ ∥₁

  opaque
    hit : T.∥ Σ[ z ∈ fst G ] Lifts z ∥₁
    hit = T.rec T.squash₁ (λ v → T.map
      (λ c → ∣ B.On.Choice.γ c ∣₂ , T.∣ v , cong ∣_∣₂ (B.On.Choice.lift-γ c) ∣₁)
      (B.On.construct K η₃ t (Coextension.v v) left (right (Coextension.v v)))) coextension

    detects : (z : fst G) → Lifts z → Outside (fst read z)
    detects = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → outside-prop _))
      λ γ → T.rec (outside-prop _) λ { (v , p) →
        T.rec2 (outside-prop _) (λ e u →
          subst Outside (sym (computes e ∣ γ ∣₂ ∙ formula e γ))
            (outside record { attaching = a ; coextension = v ; choice = record
              { extension = fst e ; restrict = snd e ; γ = γ ; lift-γ = u } }))
          extensions (Iso.fun ST.PathIdTrunc₀Iso p) }

  choose : (z : fst G) → Lifts z → Choice
  choose z p = fst read z , detects z p

  numbered : (f : ℕ → fst G) → ((z : fst G) → T.∥ Σ[ n ∈ ℕ ] f n ≡ z ∥₁) → Choice
  numbered f onto = NinthSearch.Numbered.pick (λ n → fst read (f n))
    (T.rec T.squash₁ (λ { (z , p) → T.map (λ { (n , q) → n ,
      subst Outside (cong (fst read) (sym q)) (detects z p) }) (onto z) }) hit)
