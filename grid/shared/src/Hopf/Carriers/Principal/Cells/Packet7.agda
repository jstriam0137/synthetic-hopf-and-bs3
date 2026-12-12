{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Principal.Cells.Packet7 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Carriers.Canonical.Tower.Raw7 as RawImplementation
import Hopf.Carriers.Principal.Source.Source6 as Previous
import Hopf.Carriers.Canonical.Tower.Principal7 as Principal

module Construction {ℓ : Level} (C : Type ℓ) (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q) (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → C → Type ℓ) (propT : (p q : C) → isProp (T p q))
  (inside : (q p : C) → pr q p → (d : C) → T q d → T p d) (X : Type ℓ) where
  module B = Principal.Construction C pr le weak rank ident T propT inside X
    using (module S; module P; cone; universal; lowerPair; Selection)
  module S = B.S
  module P = B.P using (TotalProgram7; restrictTotal7)
  module CC = Cochains.Construction C pr le weak rank using (lower7)
  open B using (Selection)
  module Solid (solid : (p : C) → isEquiv (S.const9 (T p) {X = X})) where
    module Q = Principal.Construction.Solid C pr le weak rank ident T propT inside X solid
      using (Input; restrictInput; readback; reader; restriction)
    module Raw = RawImplementation.Construction.Solid C pr le weak rank ident T propT inside X solid
      using (lowerInput; readback)
    module N = Previous.Construction.Solid C pr le weak rank ident T propT inside X solid using (module At)
    module Local (p : C) where
      Pack : S.Region → Type ℓ
      Pack W = Σ (P.TotalProgram7 (B.cone p) W) λ v → Σ ((q : C) → B.cone p q → W q) λ f →
        Σ (Selection (B.cone p)) λ g → Q.Input (B.cone p) W v f g
      at : (U W : S.Region) (v : P.TotalProgram7 U W) (f : (q : C) → U q → W q)
        (g : Selection U) (e : Q.Input U W v f g) (u : S.Certificate U p) → Pack W
      at U W v f g e u = P.restrictTotal7 {U = B.cone p} {V = U} {W = W} u v ,
        (λ q a → f q (u q a)) , (λ q a → g q (u q a)) ,
        Q.restrictInput {U = B.cone p} {V = U} {W = W} u v f g e
      value : (W : S.Region) → Pack W → I → S.Cochain9 W X → S.Cochain7 (B.cone p) X
      value W (v , f , g , e) i s = fst (Raw.readback (B.cone p) W v f g e i) s
      Tag = Σ (S.Cochain6 (S.Below p) X) (λ b → Σ X (λ x → b ≡ S.const6 (S.Below p) x))
      observe : (r : rank p ≡ 6) → S.Cochain7 (B.cone p) X → Tag
      observe r c = S.res6 {U = S.Below p} {V = B.cone p} (S.includeFaces (B.universal p)) {X = X} (CC.lower7 c) ,
        S.layer7 c p r (B.universal p)
    module At (U V W : S.Region) (j : (p : C) → U p → V p)
      (d : P.TotalProgram7 V W) (inc : (p : C) → V p → W p)
      (fs : Selection V) (w : Q.Input V W d inc fs) where
      d' : P.TotalProgram7 U W
      d' = P.restrictTotal7 {U = U} {V = V} {W = W} j d
      inc' : (p : C) → U p → W p
      inc' p u = inc p (j p u)
      fs' : Selection U
      fs' p u = fs p (j p u)
      w' : Q.Input U W d' inc' fs'
      w' = Q.restrictInput {U = U} {V = V} {W = W} j d inc fs w
      before : Q.reader V W d fs ≡ Q.restriction V W inc
      before = Q.readback V W d inc fs w
      after : Q.reader U W d' fs' ≡ Q.restriction U W inc'
      after = Q.readback U W d' inc' fs' w'
      module Lower = N.At U V W j (B.lowerPair {U = V} {V = W} d) inc fs (fst w) using (value; unit)
      lowerValue : (i : I) (s : S.Cochain9 W X) → Id.Identity
        (S.res6 {U = U} {V = V} j {X = X} (CC.lower7 (fst (before i) s))) (CC.lower7 (fst (after i) s))
      lowerValue = Lower.value
      lowerUnit : (i : I) (x : X) (h : I) → Id.Identity
        (S.res6 {U = U} {V = V} j {X = X} (CC.lower7 (snd (before i) x h))) (CC.lower7 (snd (after i) x h))
      lowerUnit = Lower.unit

      module Cell (p : C) (r : rank p ≡ 6) (u : S.Certificate U p) where
        module L = Local p using (Pack; at; Tag; value; observe)
        first : L.Pack W
        first = L.at V W d inc fs w (S.mapCertificate j u)
        last : L.Pack W
        last = L.at U W d' inc' fs' w' u
        same : Id.Identity {A = L.Pack W} first last
        same = Id.identity
        value : (i : I) (s : S.Cochain9 W X) → Id.Identity {A = L.Tag}
          (L.observe r (L.value W first i s)) (L.observe r (L.value W last i s))
        value i s = Id.apply (λ e → L.observe r (L.value W e i s)) same
        normal : L.Pack W → I → X → I → L.Tag
        normal (v , f , g , e) i x h = L.observe r (snd (Raw.readback (B.cone p) W v f g e i) x h)
        unit : (i : I) (x : X) (h : I) → Id.Identity {A = L.Tag}
          (normal first i x h) (normal last i x h)
        unit i x h = Id.apply (λ e → normal e i x h) same
