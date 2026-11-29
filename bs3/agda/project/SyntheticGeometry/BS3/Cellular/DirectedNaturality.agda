{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.DirectedNaturality where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr; isSet⊎)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.DirectedChart as C

record System {ℓ : Level} (V E D : Type ℓ) : Type ℓ where
  field
    corner : D → V
    side : D → E
    outgoing : (V ⊎ E) ≃ D
    corner-beta : (v : V) → corner (fst outgoing (inl v)) ≡ v
    side-beta : (e : E) → side (fst outgoing (inr e)) ≡ e
  module Chart = C.Chart V E D corner side outgoing corner-beta side-beta
open System public

module Square {ℓ : Level} {V E D V' E' D' : Type ℓ}
  (a : System V E D) (b : System V' E' D') (rd : D ≃ D')
  (h : (V ⊎ E) → (V' ⊎ E'))
  (ns : (x : V ⊎ E) → h (Chart.next a x) ≡ Chart.next b (h x))
  (gs : (d : D) → h (inl (corner a d)) ≡ inl (corner b (fst rd d)))
  (gt : (d : D) → h (inr (side a d)) ≡ inr (side b (fst rd d))) where
  directed : F.Morphism (Chart.directed-diagram a) (Chart.directed-diagram b)
  F.vertices directed = h
  F.edges directed = h
  F.left directed x = refl
  F.right directed = ns
  incidence : F.Morphism (Chart.incidence-diagram a) (Chart.incidence-diagram b)
  F.vertices incidence = h
  F.edges incidence = fst rd
  F.left incidence = gs
  F.right incidence = gt
  Result : Type ℓ
  Result = Σ[ H ∈ ((z : R.Realization (Chart.directed-diagram a))
    → fst (Chart.directed-chart b) (F.realize directed z)
      ≡ F.realize incidence (fst (Chart.directed-chart a) z)) ]
    ((x : V ⊎ E) → H (G.vertex x) ≡ refl)

module Identity {ℓ : Level} {V E D : Type ℓ} (setV : isSet V) (setE : isSet E)
  (a : System V E D) where
  setNode : isSet (V ⊎ E)
  setNode = isSet⊎ setV setE

  system-path : (b : System V E D)
    → ((d : D) → corner a d ≡ corner b d)
    → ((d : D) → side a d ≡ side b d)
    → ((x : V ⊎ E) → fst (outgoing a) x ≡ fst (outgoing b) x) → a ≡ b
  corner (system-path b pc ps po i) d = pc d i
  side (system-path b pc ps po i) d = ps d i
  outgoing (system-path b pc ps po i) = equivEq {e = outgoing a} {f = outgoing b} (funExt po) i
  corner-beta (system-path b pc ps po i) v = isProp→PathP
    (λ i → setV (pc (po (inl v) i) i) v) (corner-beta a v) (corner-beta b v) i
  side-beta (system-path b pc ps po i) e = isProp→PathP
    (λ i → setE (ps (po (inr e) i) i) e) (side-beta a e) (side-beta b e) i

  module _
    (ns : (x : V ⊎ E) → Chart.next a x ≡ Chart.next a x)
    (gs : (d : D) → inl (corner a d) ≡ inl (corner a d))
    (gt : (d : D) → inr (side a d) ≡ inr (side a d)) where
    module Q = Square a a (idEquiv D) (λ x → x) ns gs gt
    cd-id : (z : R.Realization (Chart.directed-diagram a)) → F.realize Q.directed z ≡ z
    cd-id z = F.relabel setNode Q.directed (F.identity (Chart.directed-diagram a))
      (λ _ → refl) (λ _ → refl) z ∙ F.realize-identity (Chart.directed-diagram a) z
    cg-id : (z : R.Realization (Chart.incidence-diagram a)) → F.realize Q.incidence z ≡ z
    cg-id z = F.relabel setNode Q.incidence (F.identity (Chart.incidence-diagram a))
      (λ _ → refl) (λ _ → refl) z ∙ F.realize-identity (Chart.incidence-diagram a) z
    base-homotopy : Q.Result
    fst base-homotopy z = cong (fst (Chart.directed-chart a)) (cd-id z)
      ∙ sym (cg-id (fst (Chart.directed-chart a) z))
    snd base-homotopy x = cong₂ combine beta-d beta-g ∙ sym (rUnit refl)
      where
      pd : R.Realization (Chart.directed-diagram a)
      pd = G.vertex x
      pg : R.Realization (Chart.incidence-diagram a)
      pg = G.vertex x
      combine : (pd ≡ pd) → (pg ≡ pg) → pg ≡ pg
      combine p q = cong (fst (Chart.directed-chart a)) p ∙ sym q
      beta-d : cd-id pd ≡ refl
      beta-d = sym (rUnit refl)
      beta-g : cg-id pg ≡ refl
      beta-g = sym (rUnit refl)

  along-path : (b : System V E D) → a ≡ b
    → (ns : (x : V ⊎ E) → Chart.next a x ≡ Chart.next b x)
    → (gs : (d : D) → inl (corner a d) ≡ inl (corner b d))
    → (gt : (d : D) → inr (side a d) ≡ inr (side b d))
    → Square.Result a b (idEquiv D) (λ x → x) ns gs gt
  along-path b p = J (λ b p
    → (ns : (x : V ⊎ E) → Chart.next a x ≡ Chart.next b x)
    → (gs : (d : D) → inl (corner a d) ≡ inl (corner b d))
    → (gt : (d : D) → inr (side a d) ≡ inr (side b d))
    → Square.Result a b (idEquiv D) (λ x → x) ns gs gt) base-homotopy p

  same-labels : (b : System V E D) (h : (V ⊎ E) → (V ⊎ E))
    (hv : (v : V) → h (inl v) ≡ inl v) (he : (e : E) → h (inr e) ≡ inr e)
    (vv : (d : D) → corner a d ≡ corner b d) (ee : (d : D) → side a d ≡ side b d)
    (oo : (x : V ⊎ E) → fst (outgoing a) x ≡ fst (outgoing b) (h x))
    (ns : (x : V ⊎ E) → h (Chart.next a x) ≡ Chart.next b (h x))
    (gs : (d : D) → h (inl (corner a d)) ≡ inl (corner b d))
    (gt : (d : D) → h (inr (side a d)) ≡ inr (side b d))
    → Square.Result a b (idEquiv D) h ns gs gt
  same-labels b h hv he vv ee = subst Goal (sym h-id) at-id
    where
    h-id : h ≡ (λ x → x)
    h-id = funExt λ { (inl v) → hv v ; (inr e) → he e }
    Goal : ((V ⊎ E) → (V ⊎ E)) → Type ℓ
    Goal h = (oo : (x : V ⊎ E) → fst (outgoing a) x ≡ fst (outgoing b) (h x))
      (ns : (x : V ⊎ E) → h (Chart.next a x) ≡ Chart.next b (h x))
      (gs : (d : D) → h (inl (corner a d)) ≡ inl (corner b d))
      (gt : (d : D) → h (inr (side a d)) ≡ inr (side b d))
      → Square.Result a b (idEquiv D) h ns gs gt
    at-id : Goal (λ x → x)
    at-id oo = along-path b (system-path b vv ee oo)

private
  right-singleton : {ℓ : Level} {A B : Type ℓ} (e : A ≃ B)
    → Path (Σ (Type ℓ) (λ B → A ≃ B)) (A , idEquiv A) (B , e)
  right-singleton {ℓ = ℓ} {A = A} {B = B} e = start
    ∙ cong invert (contrSinglEquiv (invEquiv e)) ∙ finish
    where
    Target : Type (ℓ-suc ℓ)
    Target = Σ (Type ℓ) (λ B → A ≃ B)
    invert : Σ (Type ℓ) (λ B → B ≃ A) → Target
    invert (B , f) = B , invEquiv f
    start : Path Target (A , idEquiv A) (A , invEquiv (idEquiv A))
    start = cong (A ,_) (sym (invEquivIdEquiv A))
    finish : Path Target (B , invEquiv (invEquiv e)) (B , e)
    finish = cong (B ,_) (equivEq {e = invEquiv (invEquiv e)} {f = e} refl)
  EquivRight : {ℓ ℓ' : Level} {A B : Type ℓ}
    (P : (B : Type ℓ) → A ≃ B → Type ℓ') → P A (idEquiv A) → (e : A ≃ B) → P B e
  EquivRight P p e = subst (λ w → P (fst w) (snd w)) (right-singleton e) p

module General {ℓ : Level} {V E D : Type ℓ} (setV : isSet V) (setE : isSet E)
  (a : System V E D) where
  Statement : {V' E' D' : Type ℓ} → V ≃ V' → E ≃ E' → D ≃ D' → Type ℓ
  Statement {V'} {E'} {D'} rv re rd = (b : System V' E' D') (h : (V ⊎ E) → (V' ⊎ E'))
    (hv : (v : V) → h (inl v) ≡ inl (fst rv v))
    (he : (e : E) → h (inr e) ≡ inr (fst re e))
    (vv : (d : D) → fst rv (corner a d) ≡ corner b (fst rd d))
    (ee : (d : D) → fst re (side a d) ≡ side b (fst rd d))
    (oo : (x : V ⊎ E) → fst rd (fst (outgoing a) x) ≡ fst (outgoing b) (h x))
    (ns : (x : V ⊎ E) → h (Chart.next a x) ≡ Chart.next b (h x))
    (gs : (d : D) → h (inl (corner a d)) ≡ inl (corner b (fst rd d)))
    (gt : (d : D) → h (inr (side a d)) ≡ inr (side b (fst rd d)))
    → Square.Result a b rd h ns gs gt

  abstract
    natural : {V' E' D' : Type ℓ} (rv : V ≃ V') (re : E ≃ E') (rd : D ≃ D') → Statement rv re rd
    natural {E'} {D'} rv re rd = EquivRight
      (λ V' rv → {E' D' : Type ℓ} (re : E ≃ E') (rd : D ≃ D') → Statement rv re rd)
      (λ {E'} {D'} re rd → EquivRight
        (λ E' re → {D' : Type ℓ} (rd : D ≃ D') → Statement (idEquiv V) re rd)
        (λ {D'} rd → EquivRight (λ D' rd → Statement (idEquiv V) (idEquiv E) rd)
          (Identity.same-labels setV setE a) rd) re rd) rv re rd
