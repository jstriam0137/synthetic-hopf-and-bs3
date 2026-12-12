{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.BoundedSectionPrincipal where

-- Constant cochains on a principal cell, through the generated bounded rank.
-- The top-cell and rank-witness comparisons are ordinary paths.
-- Geometry enters only through the displayed classifier and rank laws.
-- Sum elimination avoids normalizing the large goal during with-abstraction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_; <-irrefl; <-trans; ¬-<-zero; <-split)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Hopf.Cochains.TerminalField
import Hopf.Cochains.CertificateCover as Certificates
import Hopf.Cochains.BoundedSectionRestriction as Restriction
import Hopf.Cochains.BoundedCochains as Records
import Hopf.Cochains.BoundedViews as Views

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (reflexive : (p : Cell) → inclusive p p)
  (rank : Cell → ℕ)
  (properProp : (q p : Cell) → isProp (proper q p))
  (faceThenProper : {a b c : Cell} → inclusive a b → proper b c → proper a c)
  (strict : {q p : Cell} → proper q p → rank q < rank p)
  where

  module C = Records.Construction Cell proper inclusive weaken rank
  open C
  module View = Views.Construction Cell proper inclusive weaken rank
  open View
  module Cert = Certificates.Construction Cell inclusive reflexive
  module Restr = Restriction.Construction Cell proper inclusive weaken reflexive rank

  module Principal (U : Region)
    (propU : (q : Cell) → isProp (U q))
    (downU : Cert.DownwardClosed U)
    (p : Cell) (here : U p)
    (classify : (q : Cell) → U q → (q ≡ p) ⊎ proper q p)
    where

    hereCertificate : Certificate U p
    hereCertificate = Cert.extendCertificate downU here

    inside : (q : Cell) → Below p q → U q
    inside = includeFaces hereCertificate

    belowDown : Cert.DownwardClosed (Below p)
    belowDown = faceThenProper

    earlierCells : (k : ℕ) → rank p ≡ k
      → (q : Cell) → rank q < k → U q → Below p q
    earlierCells k rk q h u with classify q u
    ... | inl e = Empty.rec (<-irrefl (subst (λ m → m < k) (cong rank e ∙ rk) h))
    ... | inr f = f

    topOnly : (k : ℕ) → rank p ≡ k
      → (q : Cell) → rank q ≡ k → U q → q ≡ p
    topOnly k rk q r u with classify q u
    ... | inl e = e
    ... | inr f = Empty.rec (<-irrefl
      (subst (λ m → m < k) r (subst (λ m → rank q < m) rk (strict f))))

    aboveTop : (k : ℕ) → rank p < k
      → (q : Cell) → rank q ≡ k → U q → Empty.⊥
    aboveTop k smaller q r u with classify q u
    ... | inl e = <-irrefl
      (subst (λ m → m < k) (sym (cong rank e) ∙ r) smaller)
    ... | inr f = <-irrefl (subst (λ m → m < k) r (<-trans (strict f) smaller))

    module Lower = Restr.Regions (Below p) U
      (λ q → properProp q p) propU belowDown inside

    module Target (X : Type ℓ) where

      module Earlier = Lower.Target X

      abstract
        principal0 : rank p < 0 → isEquiv (const0 U {X = X})
        principal0 h = Empty.rec (¬-<-zero h)


      module Top1 (rk : rank p ≡ 0) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 0 rk hereCertificate
        (λ q r u → topOnly 0 rk q r (Cert.certificatePoint u))

      module Eval1 (rk : rank p ≡ 0) = Top1.Principal rk
        (res0 inside {X = X})
        (Earlier.sameRestriction0 (earlierCells 0 rk))
        (const0 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res0 (includeFaces u) {X = X} s ≡ const0 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res0 inside {X = X} s ≡ const0 (Below p) x)))

      evaluation1 : rank p ≡ 0 → Cochain1 U X ≃ X
      evaluation1 rk = compEquiv (cochainView1 {X = X} U)
        (Eval1.principalTopEval rk)

      abstract
        constantAtTop1 : rank p ≡ 0 → isEquiv (const1 U {X = X})
        constantAtTop1 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const1 U {X = X}) (evaluation1 rk) (idIsEquiv X)

      abstract
        lowerEquiv1 : rank p < 0 → isEquiv (lower1 {U = U} {X = X})
        lowerEquiv1 smaller = snd
          (compEquiv (cochainView1 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 0) (Certificate U)
                (λ q r u → aboveTop 0 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res0 (includeFaces u) {X = X} s ≡ const0 (Below q) x)))))

      abstract
        principal1 : rank p < 1 → isEquiv (const1 U {X = X})
        principal1 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const1 U {X = X}) (lower1 , lowerEquiv1 earlier)
            (principal0 earlier))
          constantAtTop1 (<-split bound)

      module Top2 (rk : rank p ≡ 1) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 1 rk hereCertificate
        (λ q r u → topOnly 1 rk q r (Cert.certificatePoint u))

      module Eval2 (rk : rank p ≡ 1) = Top2.Principal rk
        (res1 inside {X = X})
        (Earlier.sameRestriction1 (earlierCells 1 rk))
        (const1 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res1 (includeFaces u) {X = X} s ≡ const1 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res1 inside {X = X} s ≡ const1 (Below p) x)))

      evaluation2 : rank p ≡ 1 → Cochain2 U X ≃ X
      evaluation2 rk = compEquiv (cochainView2 {X = X} U)
        (Eval2.principalTopEval rk)

      abstract
        constantAtTop2 : rank p ≡ 1 → isEquiv (const2 U {X = X})
        constantAtTop2 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const2 U {X = X}) (evaluation2 rk) (idIsEquiv X)

      abstract
        lowerEquiv2 : rank p < 1 → isEquiv (lower2 {U = U} {X = X})
        lowerEquiv2 smaller = snd
          (compEquiv (cochainView2 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 1) (Certificate U)
                (λ q r u → aboveTop 1 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res1 (includeFaces u) {X = X} s ≡ const1 (Below q) x)))))

      abstract
        principal2 : rank p < 2 → isEquiv (const2 U {X = X})
        principal2 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const2 U {X = X}) (lower2 , lowerEquiv2 earlier)
            (principal1 earlier))
          constantAtTop2 (<-split bound)

      module Top3 (rk : rank p ≡ 2) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 2 rk hereCertificate
        (λ q r u → topOnly 2 rk q r (Cert.certificatePoint u))

      module Eval3 (rk : rank p ≡ 2) = Top3.Principal rk
        (res2 inside {X = X})
        (Earlier.sameRestriction2 (earlierCells 2 rk))
        (const2 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res2 (includeFaces u) {X = X} s ≡ const2 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res2 inside {X = X} s ≡ const2 (Below p) x)))

      evaluation3 : rank p ≡ 2 → Cochain3 U X ≃ X
      evaluation3 rk = compEquiv (cochainView3 {X = X} U)
        (Eval3.principalTopEval rk)

      abstract
        constantAtTop3 : rank p ≡ 2 → isEquiv (const3 U {X = X})
        constantAtTop3 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const3 U {X = X}) (evaluation3 rk) (idIsEquiv X)

      abstract
        lowerEquiv3 : rank p < 2 → isEquiv (lower3 {U = U} {X = X})
        lowerEquiv3 smaller = snd
          (compEquiv (cochainView3 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 2) (Certificate U)
                (λ q r u → aboveTop 2 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res2 (includeFaces u) {X = X} s ≡ const2 (Below q) x)))))

      abstract
        principal3 : rank p < 3 → isEquiv (const3 U {X = X})
        principal3 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const3 U {X = X}) (lower3 , lowerEquiv3 earlier)
            (principal2 earlier))
          constantAtTop3 (<-split bound)

      module Top4 (rk : rank p ≡ 3) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 3 rk hereCertificate
        (λ q r u → topOnly 3 rk q r (Cert.certificatePoint u))

      module Eval4 (rk : rank p ≡ 3) = Top4.Principal rk
        (res3 inside {X = X})
        (Earlier.sameRestriction3 (earlierCells 3 rk))
        (const3 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res3 (includeFaces u) {X = X} s ≡ const3 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res3 inside {X = X} s ≡ const3 (Below p) x)))

      evaluation4 : rank p ≡ 3 → Cochain4 U X ≃ X
      evaluation4 rk = compEquiv (cochainView4 {X = X} U)
        (Eval4.principalTopEval rk)

      abstract
        constantAtTop4 : rank p ≡ 3 → isEquiv (const4 U {X = X})
        constantAtTop4 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const4 U {X = X}) (evaluation4 rk) (idIsEquiv X)

      abstract
        lowerEquiv4 : rank p < 3 → isEquiv (lower4 {U = U} {X = X})
        lowerEquiv4 smaller = snd
          (compEquiv (cochainView4 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 3) (Certificate U)
                (λ q r u → aboveTop 3 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res3 (includeFaces u) {X = X} s ≡ const3 (Below q) x)))))

      abstract
        principal4 : rank p < 4 → isEquiv (const4 U {X = X})
        principal4 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const4 U {X = X}) (lower4 , lowerEquiv4 earlier)
            (principal3 earlier))
          constantAtTop4 (<-split bound)

      module Top5 (rk : rank p ≡ 4) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 4 rk hereCertificate
        (λ q r u → topOnly 4 rk q r (Cert.certificatePoint u))

      module Eval5 (rk : rank p ≡ 4) = Top5.Principal rk
        (res4 inside {X = X})
        (Earlier.sameRestriction4 (earlierCells 4 rk))
        (const4 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res4 (includeFaces u) {X = X} s ≡ const4 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res4 inside {X = X} s ≡ const4 (Below p) x)))

      evaluation5 : rank p ≡ 4 → Cochain5 U X ≃ X
      evaluation5 rk = compEquiv (cochainView5 {X = X} U)
        (Eval5.principalTopEval rk)

      abstract
        constantAtTop5 : rank p ≡ 4 → isEquiv (const5 U {X = X})
        constantAtTop5 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const5 U {X = X}) (evaluation5 rk) (idIsEquiv X)

      abstract
        lowerEquiv5 : rank p < 4 → isEquiv (lower5 {U = U} {X = X})
        lowerEquiv5 smaller = snd
          (compEquiv (cochainView5 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 4) (Certificate U)
                (λ q r u → aboveTop 4 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res4 (includeFaces u) {X = X} s ≡ const4 (Below q) x)))))

      abstract
        principal5 : rank p < 5 → isEquiv (const5 U {X = X})
        principal5 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const5 U {X = X}) (lower5 , lowerEquiv5 earlier)
            (principal4 earlier))
          constantAtTop5 (<-split bound)

      module Top6 (rk : rank p ≡ 5) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 5 rk hereCertificate
        (λ q r u → topOnly 5 rk q r (Cert.certificatePoint u))

      module Eval6 (rk : rank p ≡ 5) = Top6.Principal rk
        (res5 inside {X = X})
        (Earlier.sameRestriction5 (earlierCells 5 rk))
        (const5 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res5 (includeFaces u) {X = X} s ≡ const5 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res5 inside {X = X} s ≡ const5 (Below p) x)))

      evaluation6 : rank p ≡ 5 → Cochain6 U X ≃ X
      evaluation6 rk = compEquiv (cochainView6 {X = X} U)
        (Eval6.principalTopEval rk)

      abstract
        constantAtTop6 : rank p ≡ 5 → isEquiv (const6 U {X = X})
        constantAtTop6 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const6 U {X = X}) (evaluation6 rk) (idIsEquiv X)

      abstract
        lowerEquiv6 : rank p < 5 → isEquiv (lower6 {U = U} {X = X})
        lowerEquiv6 smaller = snd
          (compEquiv (cochainView6 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 5) (Certificate U)
                (λ q r u → aboveTop 5 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res5 (includeFaces u) {X = X} s ≡ const5 (Below q) x)))))

      abstract
        principal6 : rank p < 6 → isEquiv (const6 U {X = X})
        principal6 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const6 U {X = X}) (lower6 , lowerEquiv6 earlier)
            (principal5 earlier))
          constantAtTop6 (<-split bound)

      module Top7 (rk : rank p ≡ 6) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 6 rk hereCertificate
        (λ q r u → topOnly 6 rk q r (Cert.certificatePoint u))

      module Eval7 (rk : rank p ≡ 6) = Top7.Principal rk
        (res6 inside {X = X})
        (Earlier.sameRestriction6 (earlierCells 6 rk))
        (const6 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res6 (includeFaces u) {X = X} s ≡ const6 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res6 inside {X = X} s ≡ const6 (Below p) x)))

      evaluation7 : rank p ≡ 6 → Cochain7 U X ≃ X
      evaluation7 rk = compEquiv (cochainView7 {X = X} U)
        (Eval7.principalTopEval rk)

      abstract
        constantAtTop7 : rank p ≡ 6 → isEquiv (const7 U {X = X})
        constantAtTop7 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const7 U {X = X}) (evaluation7 rk) (idIsEquiv X)

      abstract
        lowerEquiv7 : rank p < 6 → isEquiv (lower7 {U = U} {X = X})
        lowerEquiv7 smaller = snd
          (compEquiv (cochainView7 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 6) (Certificate U)
                (λ q r u → aboveTop 6 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res6 (includeFaces u) {X = X} s ≡ const6 (Below q) x)))))

      abstract
        principal7 : rank p < 7 → isEquiv (const7 U {X = X})
        principal7 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const7 U {X = X}) (lower7 , lowerEquiv7 earlier)
            (principal6 earlier))
          constantAtTop7 (<-split bound)

      module Top8 (rk : rank p ≡ 7) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 7 rk hereCertificate
        (λ q r u → topOnly 7 rk q r (Cert.certificatePoint u))

      module Eval8 (rk : rank p ≡ 7) = Top8.Principal rk
        (res7 inside {X = X})
        (Earlier.sameRestriction7 (earlierCells 7 rk))
        (const7 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res7 (includeFaces u) {X = X} s ≡ const7 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res7 inside {X = X} s ≡ const7 (Below p) x)))

      evaluation8 : rank p ≡ 7 → Cochain8 U X ≃ X
      evaluation8 rk = compEquiv (cochainView8 {X = X} U)
        (Eval8.principalTopEval rk)

      abstract
        constantAtTop8 : rank p ≡ 7 → isEquiv (const8 U {X = X})
        constantAtTop8 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const8 U {X = X}) (evaluation8 rk) (idIsEquiv X)

      abstract
        lowerEquiv8 : rank p < 7 → isEquiv (lower8 {U = U} {X = X})
        lowerEquiv8 smaller = snd
          (compEquiv (cochainView8 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 7) (Certificate U)
                (λ q r u → aboveTop 7 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res7 (includeFaces u) {X = X} s ≡ const7 (Below q) x)))))

      abstract
        principal8 : rank p < 8 → isEquiv (const8 U {X = X})
        principal8 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const8 U {X = X}) (lower8 , lowerEquiv8 earlier)
            (principal7 earlier))
          constantAtTop8 (<-split bound)

      module Top9 (rk : rank p ≡ 8) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 8 rk hereCertificate
        (λ q r u → topOnly 8 rk q r (Cert.certificatePoint u))

      module Eval9 (rk : rank p ≡ 8) = Top9.Principal rk
        (res8 inside {X = X})
        (Earlier.sameRestriction8 (earlierCells 8 rk))
        (const8 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res8 (includeFaces u) {X = X} s ≡ const8 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res8 inside {X = X} s ≡ const8 (Below p) x)))

      evaluation9 : rank p ≡ 8 → Cochain9 U X ≃ X
      evaluation9 rk = compEquiv (cochainView9 {X = X} U)
        (Eval9.principalTopEval rk)

      abstract
        constantAtTop9 : rank p ≡ 8 → isEquiv (const9 U {X = X})
        constantAtTop9 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const9 U {X = X}) (evaluation9 rk) (idIsEquiv X)

      abstract
        lowerEquiv9 : rank p < 8 → isEquiv (lower9 {U = U} {X = X})
        lowerEquiv9 smaller = snd
          (compEquiv (cochainView9 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 8) (Certificate U)
                (λ q r u → aboveTop 8 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res8 (includeFaces u) {X = X} s ≡ const8 (Below q) x)))))

      abstract
        principal9 : rank p < 9 → isEquiv (const9 U {X = X})
        principal9 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const9 U {X = X}) (lower9 , lowerEquiv9 earlier)
            (principal8 earlier))
          constantAtTop9 (<-split bound)

      module Top10 (rk : rank p ≡ 9) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 9 rk hereCertificate
        (λ q r u → topOnly 9 rk q r (Cert.certificatePoint u))

      module Eval10 (rk : rank p ≡ 9) = Top10.Principal rk
        (res9 inside {X = X})
        (Earlier.sameRestriction9 (earlierCells 9 rk))
        (const9 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res9 (includeFaces u) {X = X} s ≡ const9 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res9 inside {X = X} s ≡ const9 (Below p) x)))

      evaluation10 : rank p ≡ 9 → Cochain10 U X ≃ X
      evaluation10 rk = compEquiv (cochainView10 {X = X} U)
        (Eval10.principalTopEval rk)

      abstract
        constantAtTop10 : rank p ≡ 9 → isEquiv (const10 U {X = X})
        constantAtTop10 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const10 U {X = X}) (evaluation10 rk) (idIsEquiv X)

      abstract
        lowerEquiv10 : rank p < 9 → isEquiv (lower10 {U = U} {X = X})
        lowerEquiv10 smaller = snd
          (compEquiv (cochainView10 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 9) (Certificate U)
                (λ q r u → aboveTop 9 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res9 (includeFaces u) {X = X} s ≡ const9 (Below q) x)))))

      abstract
        principal10 : rank p < 10 → isEquiv (const10 U {X = X})
        principal10 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const10 U {X = X}) (lower10 , lowerEquiv10 earlier)
            (principal9 earlier))
          constantAtTop10 (<-split bound)

      module Top11 (rk : rank p ≡ 10) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 10 rk hereCertificate
        (λ q r u → topOnly 10 rk q r (Cert.certificatePoint u))

      module Eval11 (rk : rank p ≡ 10) = Top11.Principal rk
        (res10 inside {X = X})
        (Earlier.sameRestriction10 (earlierCells 10 rk))
        (const10 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res10 (includeFaces u) {X = X} s ≡ const10 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res10 inside {X = X} s ≡ const10 (Below p) x)))

      evaluation11 : rank p ≡ 10 → Cochain11 U X ≃ X
      evaluation11 rk = compEquiv (cochainView11 {X = X} U)
        (Eval11.principalTopEval rk)

      abstract
        constantAtTop11 : rank p ≡ 10 → isEquiv (const11 U {X = X})
        constantAtTop11 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const11 U {X = X}) (evaluation11 rk) (idIsEquiv X)

      abstract
        lowerEquiv11 : rank p < 10 → isEquiv (lower11 {U = U} {X = X})
        lowerEquiv11 smaller = snd
          (compEquiv (cochainView11 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 10) (Certificate U)
                (λ q r u → aboveTop 10 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res10 (includeFaces u) {X = X} s ≡ const10 (Below q) x)))))

      abstract
        principal11 : rank p < 11 → isEquiv (const11 U {X = X})
        principal11 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const11 U {X = X}) (lower11 , lowerEquiv11 earlier)
            (principal10 earlier))
          constantAtTop11 (<-split bound)

      module Top12 (rk : rank p ≡ 11) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 11 rk hereCertificate
        (λ q r u → topOnly 11 rk q r (Cert.certificatePoint u))

      module Eval12 (rk : rank p ≡ 11) = Top12.Principal rk
        (res11 inside {X = X})
        (Earlier.sameRestriction11 (earlierCells 11 rk))
        (const11 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res11 (includeFaces u) {X = X} s ≡ const11 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res11 inside {X = X} s ≡ const11 (Below p) x)))

      evaluation12 : rank p ≡ 11 → Cochain12 U X ≃ X
      evaluation12 rk = compEquiv (cochainView12 {X = X} U)
        (Eval12.principalTopEval rk)

      abstract
        constantAtTop12 : rank p ≡ 11 → isEquiv (const12 U {X = X})
        constantAtTop12 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const12 U {X = X}) (evaluation12 rk) (idIsEquiv X)

      abstract
        lowerEquiv12 : rank p < 11 → isEquiv (lower12 {U = U} {X = X})
        lowerEquiv12 smaller = snd
          (compEquiv (cochainView12 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 11) (Certificate U)
                (λ q r u → aboveTop 11 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res11 (includeFaces u) {X = X} s ≡ const11 (Below q) x)))))

      abstract
        principal12 : rank p < 12 → isEquiv (const12 U {X = X})
        principal12 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const12 U {X = X}) (lower12 , lowerEquiv12 earlier)
            (principal11 earlier))
          constantAtTop12 (<-split bound)

      module Top13 (rk : rank p ≡ 12) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 12 rk hereCertificate
        (λ q r u → topOnly 12 rk q r (Cert.certificatePoint u))

      module Eval13 (rk : rank p ≡ 12) = Top13.Principal rk
        (res12 inside {X = X})
        (Earlier.sameRestriction12 (earlierCells 12 rk))
        (const12 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res12 (includeFaces u) {X = X} s ≡ const12 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res12 inside {X = X} s ≡ const12 (Below p) x)))

      evaluation13 : rank p ≡ 12 → Cochain13 U X ≃ X
      evaluation13 rk = compEquiv (cochainView13 {X = X} U)
        (Eval13.principalTopEval rk)

      abstract
        constantAtTop13 : rank p ≡ 12 → isEquiv (const13 U {X = X})
        constantAtTop13 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const13 U {X = X}) (evaluation13 rk) (idIsEquiv X)

      abstract
        lowerEquiv13 : rank p < 12 → isEquiv (lower13 {U = U} {X = X})
        lowerEquiv13 smaller = snd
          (compEquiv (cochainView13 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 12) (Certificate U)
                (λ q r u → aboveTop 12 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res12 (includeFaces u) {X = X} s ≡ const12 (Below q) x)))))

      abstract
        principal13 : rank p < 13 → isEquiv (const13 U {X = X})
        principal13 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const13 U {X = X}) (lower13 , lowerEquiv13 earlier)
            (principal12 earlier))
          constantAtTop13 (<-split bound)

      module Top14 (rk : rank p ≡ 13) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 13 rk hereCertificate
        (λ q r u → topOnly 13 rk q r (Cert.certificatePoint u))

      module Eval14 (rk : rank p ≡ 13) = Top14.Principal rk
        (res13 inside {X = X})
        (Earlier.sameRestriction13 (earlierCells 13 rk))
        (const13 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res13 (includeFaces u) {X = X} s ≡ const13 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res13 inside {X = X} s ≡ const13 (Below p) x)))

      evaluation14 : rank p ≡ 13 → Cochain14 U X ≃ X
      evaluation14 rk = compEquiv (cochainView14 {X = X} U)
        (Eval14.principalTopEval rk)

      abstract
        constantAtTop14 : rank p ≡ 13 → isEquiv (const14 U {X = X})
        constantAtTop14 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const14 U {X = X}) (evaluation14 rk) (idIsEquiv X)

      abstract
        lowerEquiv14 : rank p < 13 → isEquiv (lower14 {U = U} {X = X})
        lowerEquiv14 smaller = snd
          (compEquiv (cochainView14 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 13) (Certificate U)
                (λ q r u → aboveTop 13 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res13 (includeFaces u) {X = X} s ≡ const13 (Below q) x)))))

      abstract
        principal14 : rank p < 14 → isEquiv (const14 U {X = X})
        principal14 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const14 U {X = X}) (lower14 , lowerEquiv14 earlier)
            (principal13 earlier))
          constantAtTop14 (<-split bound)

      module Top15 (rk : rank p ≡ 14) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 14 rk hereCertificate
        (λ q r u → topOnly 14 rk q r (Cert.certificatePoint u))

      module Eval15 (rk : rank p ≡ 14) = Top15.Principal rk
        (res14 inside {X = X})
        (Earlier.sameRestriction14 (earlierCells 14 rk))
        (const14 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res14 (includeFaces u) {X = X} s ≡ const14 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res14 inside {X = X} s ≡ const14 (Below p) x)))

      evaluation15 : rank p ≡ 14 → Cochain15 U X ≃ X
      evaluation15 rk = compEquiv (cochainView15 {X = X} U)
        (Eval15.principalTopEval rk)

      abstract
        constantAtTop15 : rank p ≡ 14 → isEquiv (const15 U {X = X})
        constantAtTop15 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const15 U {X = X}) (evaluation15 rk) (idIsEquiv X)

      abstract
        lowerEquiv15 : rank p < 14 → isEquiv (lower15 {U = U} {X = X})
        lowerEquiv15 smaller = snd
          (compEquiv (cochainView15 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 14) (Certificate U)
                (λ q r u → aboveTop 14 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res14 (includeFaces u) {X = X} s ≡ const14 (Below q) x)))))

      abstract
        principal15 : rank p < 15 → isEquiv (const15 U {X = X})
        principal15 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const15 U {X = X}) (lower15 , lowerEquiv15 earlier)
            (principal14 earlier))
          constantAtTop15 (<-split bound)

      module Top16 (rk : rank p ≡ 15) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 15 rk hereCertificate
        (λ q r u → topOnly 15 rk q r (Cert.certificatePoint u))

      module Eval16 (rk : rank p ≡ 15) = Top16.Principal rk
        (res15 inside {X = X})
        (Earlier.sameRestriction15 (earlierCells 15 rk))
        (const15 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res15 (includeFaces u) {X = X} s ≡ const15 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res15 inside {X = X} s ≡ const15 (Below p) x)))

      evaluation16 : rank p ≡ 15 → Cochain16 U X ≃ X
      evaluation16 rk = compEquiv (cochainView16 {X = X} U)
        (Eval16.principalTopEval rk)

      abstract
        constantAtTop16 : rank p ≡ 15 → isEquiv (const16 U {X = X})
        constantAtTop16 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const16 U {X = X}) (evaluation16 rk) (idIsEquiv X)

      abstract
        lowerEquiv16 : rank p < 15 → isEquiv (lower16 {U = U} {X = X})
        lowerEquiv16 smaller = snd
          (compEquiv (cochainView16 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 15) (Certificate U)
                (λ q r u → aboveTop 15 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res15 (includeFaces u) {X = X} s ≡ const15 (Below q) x)))))

      abstract
        principal16 : rank p < 16 → isEquiv (const16 U {X = X})
        principal16 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const16 U {X = X}) (lower16 , lowerEquiv16 earlier)
            (principal15 earlier))
          constantAtTop16 (<-split bound)

      module Top17 (rk : rank p ≡ 16) = UniqueTop
        Cell rank (Certificate U) (Cert.certificateIsProp U propU)
        p 16 rk hereCertificate
        (λ q r u → topOnly 16 rk q r (Cert.certificatePoint u))

      module Eval17 (rk : rank p ≡ 16) = Top17.Principal rk
        (res16 inside {X = X})
        (Earlier.sameRestriction16 (earlierCells 16 rk))
        (const16 (Below p) {X = X})
        (λ s q r u → Σ X (λ x →
          res16 (includeFaces u) {X = X} s ≡ const16 (Below q) x))
        (λ s → idEquiv (Σ X (λ x →
          res16 inside {X = X} s ≡ const16 (Below p) x)))

      evaluation17 : rank p ≡ 16 → Cochain17 U X ≃ X
      evaluation17 rk = compEquiv (cochainView17 {X = X} U)
        (Eval17.principalTopEval rk)

      abstract
        constantAtTop17 : rank p ≡ 16 → isEquiv (const17 U {X = X})
        constantAtTop17 rk =
          isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const17 U {X = X}) (evaluation17 rk) (idIsEquiv X)

      abstract
        lowerEquiv17 : rank p < 16 → isEquiv (lower17 {U = U} {X = X})
        lowerEquiv17 smaller = snd
          (compEquiv (cochainView17 {X = X} U)
            (Σ-contractSnd (λ s →
              vacantFields (λ q → rank q ≡ 16) (Certificate U)
                (λ q r u → aboveTop 16 smaller q r (Cert.certificatePoint u))
                (λ q r u → Σ X (λ x →
                  res16 (includeFaces u) {X = X} s ≡ const16 (Below q) x)))))

      abstract
        principal17 : rank p < 17 → isEquiv (const17 U {X = X})
        principal17 bound = Sum.rec
          (λ earlier → isEquiv[equivFunA≃B∘f]→isEquiv[f]
            (const17 U {X = X}) (lower17 , lowerEquiv17 earlier)
            (principal16 earlier))
          constantAtTop17 (<-split bound)

