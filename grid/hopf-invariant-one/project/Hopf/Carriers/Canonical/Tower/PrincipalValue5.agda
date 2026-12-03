{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Tower.PrincipalValue5 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IC
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Boundary.Evaluation.CornerData as CornerData
import Hopf.Carriers.Canonical.Tower.Principal5 as Data
import Hopf.Carriers.Boundary.Evaluation.Value5 as RawAction
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluationIdentity4 as Previous

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where

  module D = Data.Construction Cell proper inclusive weaken rank ident T propT inside X
  open D public using (module S; module P; Selection; lowerPair; cone; universal)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module Z = D.Solid solid
    module Q = Z
    module Raw = Z.Q
    module R = RawAction.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
    module N = Previous.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid
    module CC = Cochains.Construction Cell proper inclusive weaken rank

    module Local (p : Cell) where
      Pack : S.Region → Type ℓ
      Pack V = Σ (P.TotalProgram5 (cone p) V) λ d → Σ ((q : Cell) → cone p q → V q) λ inc →
        Σ (Selection (cone p)) λ fs → Raw.Input (cone p) V d inc fs
      at : (U V : S.Region) (d : P.TotalProgram5 U V) (inc : (q : Cell) → U q → V q)
        (fs : Selection U) (w : Raw.Input U V d inc fs) (u : S.Certificate U p) → Pack V
      at U V d inc fs w u =
        P.restrictTotal5 {U = cone p} {V = U} {W = V} u d ,
        (λ q a → inc q (u q a)) , (λ q a → fs q (u q a)) ,
        Raw.restrictInput {U = cone p} {V = U} {W = V} u d inc fs w
      apply : (V W : S.Region) (j : (q : Cell) → V q → W q) → Pack V → Pack W
      apply V W j (d , inc , fs , w) = P.mapTotal5 {U = cone p} {V = V} {W = W} j d ,
        (λ q v → j q (inc q v)) , fs , Raw.mapInput {U = cone p} {V = V} {W = W} j d inc fs w
      value : (V : S.Region) → Pack V → I → S.Cochain9 V X → S.Cochain5 (cone p) X
      value V (d , inc , fs , w) i s = fst (Raw.readback (cone p) V d inc fs w i) s
      action : (V W : S.Region) (j : (q : Cell) → V q → W q) (v : Pack V) (i : I) (s : S.Cochain9 W X) →
        Id.Identity (value V v i (S.res9 j {X = X} s)) (value W (apply V W j v) i s)
      action V W j (d , inc , fs , w) i s = R.mapValue {U = cone p} {V = V} {W = W} j d inc fs w i s
      Tag = Σ (S.Cochain4 (S.Below p) X) (λ b → Σ X (λ x → b ≡ S.const4 (S.Below p) x))
      observe : (r : rank p ≡ 4) → S.Cochain5 (cone p) X → Tag
      observe r c = S.res4 {U = S.Below p} {V = cone p} (S.includeFaces (universal p)) {X = X} (CC.lower5 c) ,
        S.layer5 c p r (universal p)
      module At (U V W : S.Region) (j : (q : Cell) → V q → W q)
        (d : P.TotalProgram5 U V) (inc : (q : Cell) → U q → V q) (fs : Selection U) (w : Raw.Input U V d inc fs)
        (u : S.Certificate U p) where
        first = at U V d inc fs w u
        last = at U W (P.mapTotal5 {U = U} {V = V} {W = W} j d) (λ q v → j q (inc q v)) fs
          (Raw.mapInput {U = U} {V = V} {W = W} j d inc fs w) u
        reindex : Id.Identity {A = Pack W} (apply V W j first) last
        reindex = Id.identity
        cell : (r : rank p ≡ 4) (i : I) (s : S.Cochain9 W X) → Id.Identity {A = Tag}
          (observe r (value V first i (S.res9 j {X = X} s))) (observe r (value W last i s))
        cell r i s = Id.apply (observe r) (IC.compose (action V W j first i s)
          (Id.apply (λ pack → value W pack i s) reindex))

    module Run (U V W : S.Region) (j : (q : Cell) → V q → W q)
      (d : P.TotalProgram5 U V) (inc : (q : Cell) → U q → V q) (fs : Selection U) (w : Q.Input U V d inc fs) where
      before = Q.readback U V d inc fs w
      after = Q.readback U W (P.mapTotal5 {U = U} {V = V} {W = W} j d)
        (λ q v → j q (inc q v)) fs (Q.mapInput {U = U} {V = V} {W = W} j d inc fs w)
      lower : (i : I) (s : S.Cochain9 W X) → Id.Identity {A = S.Cochain4 U X}
        (CC.lower5 (fst (before i) (S.res9 j {X = X} s))) (CC.lower5 (fst (after i) s))
      lower i s = Id.apply (λ t → fst (t i) s)
        (Id.reverse (N.mapIdentity {U = U} {V = V} {W = W} j (lowerPair d) inc fs (Q.lowerInput w)))
      line : (i : I) (s : S.Cochain9 W X) → fst (before i) (S.res9 j {X = X} s) ≡ fst (after i) s
      line i s a = S.cochain5 (Right.rightPath (lower i s) a)
        (λ p r u → snd (Right.rightPath (Local.At.cell p U V W j d inc fs w u r i s) a))
      right : (i : I) (s : S.Cochain9 W X) (a : I) → Id.Identity {A = S.Cochain5 U X} (line i s a) (fst (after i) s)
      right i s a = Id.identity {x = fst (after i) s}
    mapValue : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (d : P.TotalProgram5 U V) (inc : (p : Cell) → U p → V p) (fs : Selection U)
      (w : Q.Input U V d inc fs) (i : I) (s : S.Cochain9 W X) →
      Id.Identity {A = S.Cochain5 U X}
        (fst (Q.readback U V d inc fs w i) (S.res9 j {X = X} s))
        (fst (Q.readback U W (P.mapTotal5 {U = U} {V = V} {W = W} j d)
          (λ q v → j q (inc q v)) fs (Q.mapInput {U = U} {V = V} {W = W} j d inc fs w) i) s)
    mapValue {U = U} {V = V} {W = W} j d inc fs w i s = Run.right U V W j d inc fs w i s i0
